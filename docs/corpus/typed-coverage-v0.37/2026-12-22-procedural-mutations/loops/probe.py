#!/usr/bin/env python3
"""Compare standalone SQL, RETURN QUERY and PL/pgSQL record FOR sources on PostgreSQL 16.15."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import sys

ROOT = next(p for p in Path(__file__).resolve().parents
            if (p / "scripts/check_initial_database_transitions_cli.py").is_file())
sys.path.insert(0, str(ROOT / "scripts"))
from check_initial_database_transitions_cli import local_cluster
from check_postgresql_grammar_cli import require, strict_json

SETUP = [
    "CREATE ROLE probe_runner NOLOGIN",
    "CREATE SCHEMA typed_probe AUTHORIZATION probe_runner",
    "SET LOCAL ROLE probe_runner",
    "SET LOCAL search_path = typed_probe, pg_catalog",
    "CREATE TYPE cell AS (x int)",
    "CREATE TABLE dst(id int PRIMARY KEY, c cell, a cell[])",
    "INSERT INTO dst(id) VALUES (1)",
]
CALL = "SELECT * FROM loop_probe()"
STORE = "SELECT id,(c).x,(a[1]).x,array_lower(a,1),array_upper(a,1) FROM dst"
ABSENT = "SELECT to_regprocedure('loop_probe()') IS NULL"
INITIAL = [(1, None, None, None, None)]
FUNCTION = "CREATE FUNCTION loop_probe() RETURNS TABLE (vx int,vy int) LANGUAGE plpgsql AS $$ "
WRAPPERS = {
    "direct": "{}",
    "returnQuery": FUNCTION + "BEGIN RETURN QUERY {}; END $$",
    "recordFor": FUNCTION + "DECLARE r record; BEGIN FOR r IN {} LOOP vx:=r.x; vy:=r.y; RETURN NEXT; END LOOP; END $$",
}
COMMANDS = {
    "update": "UPDATE dst SET ",
    "upsert": "INSERT INTO dst(id) VALUES (1) ON CONFLICT(id) DO UPDATE SET ",
}
TARGETS = {
    "wholeColumns": "c = ROW(2), a = ARRAY[ROW(3)::cell]",
    "separateFields": "c.x=2, a[1].x=3",
    "groupRow": "(c.x,a[1].x) = ROW(2,3)",
    "groupSelect": "(c.x,a[1].x) = (SELECT 2,3)",
}
# Pin the ordered native SQL, including canonical spellings, before starting the server.
PINS = {
    "source": "30fa50de54cca7feb5ca23290fbd122316d300530a17e4a22bddc2c6dea5d061",
    "prior": "c4ff95b22e4a957e40a7e799e0a2a2c65f70b1e79edf4214d455b178de1c1aaa",
    "first": "9019922f9a06dcfff4547bf0b316e7c875385e9b5170d14d65d278133112a9d5",
}


def queries():
    yield "select", None, "SELECT 2 AS x,3 AS y"
    for name, start in COMMANDS.items():
        for target, assignment in TARGETS.items():
            yield name, target, start + assignment + " RETURNING (c).x AS x,(a[1]).x AS y"


def cases():
    for name, target, query in queries():
        for cte in (False, True):
            body = ("WITH changed(u,v) AS (" + query + ") SELECT u AS x,v AS y FROM changed") if cte else query
            for wrapper, template in WRAPPERS.items():
                yield dict(command=name, target=target, cte=cte, wrapper=wrapper, sql=template.format(body))


def digest(value):
    return sha256(json.dumps(value, separators=(",", ":"), sort_keys=True).encode()).hexdigest()


def binary_sha(path):
    h = sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def typed(binary, sql):
    proc = subprocess.run([binary, "--postgres-typed"], input=sql, text=True, capture_output=True, timeout=30)
    require(proc.returncode in (0, 3) and not proc.stderr, (sql, proc.returncode, proc.stderr))
    report = strict_json(proc.stdout)
    require(report["profile"] == "postgresql-16.15-typed-script" and report["parseMode"] == "default", report)
    if proc.returncode:
        require(report["status"] == "typed-unavailable" and "in PL/pgSQL" in report["diagnostic"], report)
        return dict(status=report["status"], exit=proc.returncode, diagnostic=report["diagnostic"])
    require(report["status"] == "typed", report)
    item, = report["statements"]
    return dict(status="typed", canonical=item["canonical"], ast=item["ast"])


def parse(binary, case):
    row = typed(binary, case["sql"])
    if row["status"] == "typed":
        require(typed(binary, row["canonical"]) == row, ("round trip", case))
        ast = row.pop("ast")
        tag, = ast
        if case["wrapper"] != "direct":
            block = ast["routine"]["definition"]["body"]["plpgsql"]["block"]
            if case["wrapper"] == "recordFor":
                require(block["constructor"] == "declared" and block["locals"] == [{"recordVar": {"name": "r"}}], block)
                block = block["body"]
                require(block["constructor"] in ("forQuery", "forRows"), block)
            else:
                require(block["constructor"] in ("returnRows", "mutationRows"), block)
            tag = block["constructor"]
        row.update(astSha256=digest(ast), tag=tag, roundTrip=True)
    return row


def pins(rows):
    return {
        "source": digest([SETUP, CALL, STORE, ABSENT, [r["sql"] for r in rows]]),
        **{label: digest([r[label].get("canonical") for r in rows]) for label in ("prior", "first")},
    }


def native(db, row, sql):
    """Execute each function after creation, check results and a complete rollback."""
    with db.transaction(force_rollback=True):
        result = db.execute(sql, prepare=True)
        if row["wrapper"] != "direct":
            result = db.execute(CALL, prepare=True)
        require(result.fetchall() == [(2, 3)], ("output", sql))
        expected = INITIAL if row["command"] == "select" else [(1, 2, 3, 1, 1)]
        require(db.execute(STORE).fetchall() == expected, ("storage", sql))
    require(db.execute(STORE).fetchall() == INITIAL and db.execute(ABSENT).fetchone() == (True,), ("rollback", sql))
    return "00000"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for arg in ("prior", "first", "local-bin"):
        parser.add_argument("--" + arg, required=True, type=Path)
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    bins = {"prior": args.prior.resolve(), "first": args.first.resolve()}
    hashes = {name: binary_sha(path) for name, path in bins.items()}
    rows = list(cases())
    require(len({r["sql"] for r in rows}) == len(rows) == 54, "fixture drift")
    for row in rows:
        for name, path in bins.items():
            row[name] = parse(path, row)
        if row["prior"]["status"] == "typed":
            require(row["prior"] == row["first"], ("prior typed result changed", row))
    require(hashes == {name: binary_sha(path) for name, path in bins.items()}, "binary changed")
    require(pins(rows) == PINS, ("review source and generated SQL before execution", pins(rows)))
    with local_cluster(args.local_bin.resolve()) as db, db.transaction(force_rollback=True):
        for sql in SETUP:
            db.execute(sql, prepare=True)
        require(db.execute("SELECT current_user,current_schema,current_setting('is_superuser')").fetchone()
                == ("probe_runner", "typed_probe", "off"), "wrong role or schema")
        for row in rows:
            row["native"] = native(db, row, row["sql"])
            for name in bins:
                if "canonical" in row[name]:
                    row[name]["nativeCanonical"] = native(db, row, row[name]["canonical"])
    counts = {}
    for wrapper in WRAPPERS:
        group = [r for r in rows if r["wrapper"] == wrapper]
        counts[wrapper] = {"native": len(group),
                           **{n: sum(r[n]["status"] == "typed" for r in group) for n in bins}}
    evidence = dict(postgres=160015, setup=SETUP, call=CALL, store=STORE, pins=PINS,
                    binaries=hashes, counts=counts, cases=rows)
    result = json.dumps(evidence, indent=2, sort_keys=True) + "\n"
    if args.output:
        args.output.write_text(result, encoding="utf-8")
    else:
        sys.stdout.write(result)


if __name__ == "__main__":
    main()
