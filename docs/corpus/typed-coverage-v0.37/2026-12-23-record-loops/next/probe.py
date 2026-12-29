#!/usr/bin/env python3
"""Label-qualified PL/pgSQL cursor references and row destinations on PostgreSQL 16.15."""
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
from check_postgresql_grammar_cli import inventory, require, strict_json, validate_report

SETUP = [
    "CREATE ROLE probe_runner NOLOGIN",
    "CREATE SCHEMA typed_probe AUTHORIZATION probe_runner",
    "SET LOCAL ROLE probe_runner",
    "SET LOCAL search_path = typed_probe, pg_catalog",
    "CREATE TYPE cell AS (x int)",
    "CREATE TABLE dst(id int PRIMARY KEY, c cell, a cell[])",
    "INSERT INTO dst(id) VALUES (1)",
]
CALL = "SELECT * FROM next_probe()"
STORE = "SELECT id,(c).x,(a[1]).x,array_lower(a,1),array_upper(a,1) FROM dst"
ABSENT = "SELECT to_regprocedure('next_probe()') IS NULL"
INITIAL = [(1, None, None, None, None)]
RET = " RETURNING (c).x AS x,(a[1]).x AS y"
QUERIES = {
    "read": "SELECT 2 AS x,3 AS y",
    "wholeUpdate": "UPDATE dst SET c=ROW(2),a=ARRAY[ROW(3)::cell]" + RET,
    "groupedUpdate": "UPDATE dst SET (c.x,a[1].x)=(SELECT 2,3)" + RET,
    "fieldUpsert": "INSERT INTO dst(id) VALUES(1) ON CONFLICT(id) DO UPDATE SET c.x=2,a[1].x=3" + RET,
}
HEAD = "CREATE FUNCTION next_probe() RETURNS TABLE (vx int,vy int) LANGUAGE plpgsql AS $$ <<src>> DECLARE "
TAIL = " END src $$"
TEMPLATES = {
    "cursorFor": ("cur CURSOR FOR {sql}; BEGIN <<emit_loop>> FOR r IN {q}cur LOOP "
                  "vx:=r.x; vy:=r.y; RETURN NEXT; END LOOP emit_loop;"),
    "cursorFetch": ("cur CURSOR FOR {sql}; BEGIN OPEN {q}cur; FETCH {q}cur INTO vx,vy; "
                    "CLOSE {q}cur; RETURN NEXT;"),
    "fieldFor": ("r record; BEGIN SELECT 0 AS x,0 AS y INTO r; <<emit_loop>> FOR {q}r.x,{q}r.y IN {sql} "
                 "LOOP vx:=r.x; vy:=r.y; RETURN NEXT; END LOOP emit_loop;"),
}
SOURCE = "2dc036190c5f31aba5268e5762c93c7ceced5330af62b0bd9535716fa8d8e78e"
PINS = {
    "prior": "37eec251cd4d1960730d62ed45ac84c364f339e40699713d05210ab190f27b73",
    "first": "ce4bcfce73ea27c2ae86ac87952496c8c5ee2c885aa5552990bae540a866bf13",
}


def cases():
    for source, query in QUERIES.items():
        for wrapper, template in TEMPLATES.items():
            for qualified in (False, True):
                sql = HEAD + template.format(sql=query, q="src." if qualified else "") + TAIL
                yield dict(source=source, wrapper=wrapper, qualified=qualified, sql=sql)


def digest(value):
    return sha256(json.dumps(value, sort_keys=True, separators=(",", ":")).encode()).hexdigest()


def binary_sha(path):
    h = sha256()
    with path.open("rb") as stream:
        for data in iter(lambda: stream.read(1 << 20), b""):
            h.update(data)
    return h.hexdigest()


def source_digest(rows):
    return digest([SETUP, CALL, STORE, ABSENT, [r["sql"] for r in rows]])


def run(binary, mode, sql):
    p = subprocess.run([binary, mode], input=sql, text=True, capture_output=True, timeout=30)
    require(p.returncode in (0, 3) and not p.stderr, (mode, sql, p.returncode, p.stderr))
    return p.returncode, strict_json(p.stdout)


def raw(binary, sql, domain, family="CreateFunctionStmt"):
    code, result = run(binary, "--postgres-grammar", sql)
    require(code == 0, result)
    validate_report(result, sql, family=family, domain=domain)
    return dict(status=result["status"], sha256=digest(result))


def typed(binary, sql):
    code, result = run(binary, "--postgres-typed", sql)
    require(result["profile"] == "postgresql-16.15-typed-script" and result["parseMode"] == "default", result)
    if code:
        require(result["status"] == "typed-unavailable" and "in PL/pgSQL" in result["diagnostic"], result)
        return dict(status=result["status"], exit=code, diagnostic=result["diagnostic"])
    require(result["status"] == "typed", result)
    item, = result["statements"]
    return dict(status="typed", canonical=item["canonical"], ast=item["ast"])


def parse(binary, row, domain, trees):
    sql = row["sql"]
    grammar = raw(binary, sql, domain)
    result = typed(binary, sql)
    if result["status"] == "typed":
        canonical = result["canonical"]
        require(typed(binary, canonical) == result, ("unstable replay", sql))
        ast = result.pop("ast")
        block = ast["routine"]["definition"]["body"]["plpgsql"]["block"]
        require(block["constructor"] == "namedBlock" and block["label"] == "src", block)
        body = block["body"]
        if row["wrapper"] == "fieldFor":
            body = body["next"]
            require(body["constructor"] == "forRows" and body["label"] == "emit_loop", body)
            source = body["source"]
        else:
            if row["wrapper"] == "cursorFor":
                require(body["constructor"] == "forCursor" and body["label"] == "emit_loop", body)
            else:
                expected = "qualifiedCursor" if row["qualified"] else "cursorAction"
                require(body["constructor"] == expected, body)
            declaration, = block["decls"]
            source = declaration.get("cursorStatement", {}).get("source")
        if row["source"] in {"groupedUpdate", "fieldUpsert"}:
            require(source["mutationRows"]["tree"] == trees[row["source"]]["mutationTree"]["program"],
                    ("different standalone and procedural trees", sql))
        result.update(roundTrip=True, astSha256=digest(ast), tag=body["constructor"],
                      canonicalRaw=raw(binary, canonical, domain))
    result["raw"] = grammar
    return result


def interpret(binary, rows, domain):
    """Check each embedded SQL command on its own before examining its PL/pgSQL context."""
    trees = {}
    direct = {}
    for key, sql in QUERIES.items():
        report = typed(binary, sql)
        require(report["status"] == "typed" and typed(binary, report["canonical"]) == report, sql)
        ast = report.pop("ast")
        trees[key] = ast
        report.update(raw=raw(binary, sql, domain, family=None), astSha256=digest(ast), roundTrip=True)
        direct[key] = report
    return direct, [parse(binary, row, domain, trees) for row in rows]


def native(db, source, sql):
    """Execute a reviewed function and check the returned row and exact changes before rollback."""
    with db.transaction(force_rollback=True):
        db.execute(sql, prepare=True)
        result = db.execute(CALL, prepare=True).fetchall()
        after = db.execute(STORE).fetchall()
        require(result == [(2, 3)], ("unexpected result", sql, result))
        expected = INITIAL if source == "read" else [(1, 2, 3, 1, 1)]
        require(after == expected, ("unexpected stored values", sql, after))
    require(db.execute(STORE).fetchall() == INITIAL and db.execute(ABSENT).fetchone() == (True,), ("rollback", sql))
    return dict(create="00000", invoke="00000", returned=result, stored=after, rollback=True)


def compare(bins, local_bin):
    rows = list(cases())
    require(len({r["sql"] for r in rows}) == len(rows) == 24 and source_digest(rows) == SOURCE, "fixture drift")
    domain = inventory()
    hashes = {k: binary_sha(p) for k, p in bins.items()}
    for name, path in bins.items():
        direct, reports = interpret(path, rows, domain)
        require(digest([direct, reports]) == PINS[name], ("review the generated SQL before execution", name))
        if name == "prior":
            controls = direct
        else:
            require(direct == controls, "standalone SQL drift")
        for row, report in zip(rows, reports, strict=True):
            row[name] = report
    require(hashes == {k: binary_sha(p) for k, p in bins.items()}, "binary changed")
    for row in rows:
        prior, first = row["prior"], row["first"]
        require(prior["raw"] == first["raw"], ("grammar evidence changed", row["sql"]))
        if prior["status"] == "typed":
            require(prior == first, ("prior typed result changed", row["sql"]))
    with local_cluster(local_bin.resolve()) as db, db.transaction(force_rollback=True):
        for sql in SETUP:
            db.execute(sql, prepare=True)
        require(db.execute("SELECT current_user,current_schema,current_setting('is_superuser')").fetchone()
                == ("probe_runner", "typed_probe", "off"), "wrong role or schema")
        for row in rows:
            result = native(db, row["source"], row["sql"])
            row["native"] = result
            for name in bins:
                if "canonical" in row[name]:
                    replay = native(db, row["source"], row[name]["canonical"])
                    require(replay == result, ("native drift", row["sql"]))
                    row[name]["nativeCanonical"] = replay
    counts = []
    for wrapper in TEMPLATES:
        for qualified in (False, True):
            group = [r for r in rows if r["wrapper"] == wrapper and r["qualified"] == qualified]
            counts.append(dict(wrapper=wrapper, qualified=qualified, native=len(group),
                               rawBoth=sum(r["first"]["raw"]["status"] == "grammar-accepted" for r in group),
                               **{n: sum(r[n]["status"] == "typed" for r in group) for n in bins}))
    return dict(postgres=160015, setup=SETUP, call=CALL, store=STORE, initial=INITIAL, pins=PINS,
                sourceSha256=SOURCE, binaries=hashes, counts=counts, queries=QUERIES, standaloneBoth=controls, cases=rows)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for arg in ("prior", "first", "local-bin"):
        parser.add_argument("--" + arg, required=True, type=Path)
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    result = compare({"prior": args.prior.resolve(), "first": args.first.resolve()}, args.local_bin)
    text = json.dumps(result, indent=2, sort_keys=True) + "\n"
    if args.output:
        args.output.write_text(text, encoding="utf-8")
    else:
        sys.stdout.write(text)


if __name__ == "__main__":
    main()
