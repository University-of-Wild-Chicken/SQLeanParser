#!/usr/bin/env python3
"""Compare typed PL/pgSQL loop and cursor sources on an isolated PostgreSQL 16.15 instance."""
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
BASE = ROOT / "docs/corpus/typed-coverage-v0.37/2026-12-22-procedural-mutations/loops/results.json"
BASE_SHA = "dfbe4abce870af89f9ef13defc80685fb1e15f4a7eec52bea3aa49c68b864f4a"
SOURCE = "a3e23c02a0b84556481afaa214c0ba0b3ced5bc6306ce42a6a63906e4980f417"
PINS = {
    "prior": {
        "canonical": "f524684cc8e5f0b50f110fde5b8351e20a099373ab2aa9b20083060160490b2a",
        "astSha256": "0c2fab05667312b63e702ccb209eeecc17c2d04bac3121e617a5a22ad82a4ed3",
        "diagnostic": "9c01f0a5fa750973788565b4e26ee894ecdd5c808bcc0fad183d3123475e9a76",
    },
    "first": {
        "canonical": "77e1f7f1bd6ef5af8da745da233f7a20faa6f5469f540fa89aafd895e533c43f",
        "astSha256": "2dd3adcca02402613339756d849f60e677bdf5cfe8be9e60f572985da526696d",
        "diagnostic": "633d3f1691ba8dd28a0fea7165803ab660d96bccc7da27972a0feb5bfde28bca",
    },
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


EXTRA_WRAPPERS = {
    "scalarFor": FUNCTION + "BEGIN FOR vx,vy IN {} LOOP RETURN NEXT; END LOOP; END $$",
    "fieldFor": (FUNCTION + "DECLARE r record; BEGIN SELECT 0 AS x,0 AS y INTO r; FOR r.x,r.y IN {} "
                 "LOOP vx:=r.x; vy:=r.y; RETURN NEXT; END LOOP; END $$"),
    "openFor": (FUNCTION + "DECLARE cur refcursor; BEGIN OPEN cur NO SCROLL FOR {}; FETCH cur INTO vx,vy; "
                "CLOSE cur; RETURN NEXT; END $$"),
    "qualifiedOpen": (FUNCTION + "<<blk>> DECLARE cur refcursor; BEGIN OPEN blk.cur FOR {}; "
                      "FETCH blk.cur INTO vx,vy; CLOSE blk.cur; RETURN NEXT; END $$"),
    "cursorFor": (FUNCTION + "DECLARE cur NO SCROLL CURSOR FOR {}; BEGIN OPEN cur; FETCH cur INTO vx,vy; "
                  "CLOSE cur; RETURN NEXT; END $$"),
    "boundFor": (FUNCTION + "DECLARE cur CURSOR FOR {}; BEGIN FOR r IN cur LOOP vx:=r.x; vy:=r.y; "
                 "RETURN NEXT; END LOOP; END $$"),
}


def extras():
    selected = {("select", None, False), ("update", "wholeColumns", False),
                ("update", "groupSelect", False), ("upsert", "separateFields", True)}
    for row in cases():
        if row["wrapper"] == "direct" and (row["command"], row["target"], row["cte"]) in selected:
            for wrapper, template in EXTRA_WRAPPERS.items():
                yield dict(row, wrapper=wrapper, sql=template.format(row["sql"]))


def nonrows():
    for command, sql in [
        ("update", "UPDATE dst SET c.x=2,a[1].x=3"),
        ("merge", "MERGE INTO dst t USING (VALUES (1)) s(id) ON t.id=s.id "
                  "WHEN MATCHED THEN UPDATE SET c.x=2,a[1].x=3"),
    ]:
        yield dict(command=command, target="separateFields", cte=False, wrapper="recordFor",
                   sql=WRAPPERS["recordFor"].format(sql))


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


def shape(row, ast, direct):
    """Compare every new productive row source with its standalone SQL tree."""
    wrapper = row["wrapper"]
    key = row["command"], row["target"], row["cte"]
    tag, = ast
    if wrapper == "direct":
        direct[key] = ast
        return tag
    block = ast["routine"]["definition"]["body"]["plpgsql"]["block"]
    if wrapper == "returnQuery":
        require(block["constructor"] in ("returnRows", "mutationRows"), block)
        return block["constructor"]
    source = None
    if wrapper in {"cursorFor", "boundFor"}:
        decl, = block["locals"]
        tag, = decl
        require(tag in {"cursor", "cursorStatement"}, decl)
        source = decl[tag].get("source")
    else:
        if block["constructor"] in {"declared", "namedBlock"}:
            block = block["body"]
        if wrapper == "fieldFor":
            block = block["next"]
        tag = block["constructor"]
        if wrapper == "qualifiedOpen":
            require(tag == "qualifiedCursor", block)
            source = block["command"]["openFor"]["source"]
        elif wrapper == "openFor":
            require(tag in {"openRows", "openQuery"}, block)
            source = block.get("source")
        else:
            require(tag in {"forRows", "forQuery"}, block)
            source = block.get("source")
            if tag == "forRows":
                targets = {"recordFor": [["r", None]], "fieldFor": [["r", "x"], ["r", "y"]],
                           "scalarFor": [["vx", None], ["vy", None]]}
                require(block["targets"] == targets[wrapper], block)
    if row["target"] not in {None, "wholeColumns"}:
        tree = source["mutationRows"]["tree"]
        if row["group"] == "nonrows":
            require(row["command"] in tree, tree)
        else:
            require(tree == direct[key]["mutationTree"]["program"], ("different written tree", row["sql"]))
    return tag


def parse(binary, row, direct):
    result = typed(binary, row["sql"])
    if result["status"] == "typed":
        require(typed(binary, result["canonical"]) == result, ("round trip", row["sql"]))
        ast = result.pop("ast")
        result.update(astSha256=digest(ast), tag=shape(row, ast, direct), roundTrip=True)
    return result


def native(db, row, sql):
    """Check the actual invocation, including commands without a row descriptor."""
    import psycopg
    state = "00000"
    with db.transaction(force_rollback=True):
        result = db.execute(sql, prepare=True)
        if row["group"] == "nonrows":
            try:
                with db.transaction():
                    db.execute(CALL, prepare=True).fetchall()
            except psycopg.Error as exc:
                state = exc.sqlstate
            require(state == "42P11", ("non-row source", sql, state))
            expected = INITIAL
        else:
            if row["wrapper"] != "direct":
                result = db.execute(CALL, prepare=True)
            require(result.fetchall() == [(2, 3)], ("output", sql))
            expected = INITIAL if row["command"] == "select" else [(1, 2, 3, 1, 1)]
        require(db.execute(STORE).fetchall() == expected, ("storage", sql))
    require(db.execute(STORE).fetchall() == INITIAL and db.execute(ABSENT).fetchone() == (True,), ("rollback", sql))
    return state


def compare(bins, local_bin):
    old = BASE.read_bytes()
    require(sha256(old).hexdigest() == BASE_SHA, "historical replay digest")
    before = strict_json(old.decode("utf-8"))
    groups = {"original": list(cases()), "adjacent": list(extras()), "nonrows": list(nonrows())}
    require(len(before["cases"]) == len(groups["original"]) == 54, "historical population")
    for row, original in zip(groups["original"], before["cases"]):
        require(all(original[k] == v for k, v in row.items()) and original["native"] == "00000", row)
    rows = [dict(row, group=name) for name, group in groups.items() for row in group]
    require(len({r["sql"] for r in rows}) == len(rows) == 80, "fixture drift")
    require(digest([SETUP, CALL, STORE, ABSENT, [r["sql"] for r in rows]]) == SOURCE, "source drift")
    hashes = {name: binary_sha(path) for name, path in bins.items()}
    pins = {}
    for name, path in bins.items():
        direct = {}
        for row in rows:
            row[name] = parse(path, row, direct)
        pins[name] = {key: digest([r[name].get(key) for r in rows]) for key in PINS[name]}
        require(pins[name] == PINS[name], ("review ASTs, diagnostics and canonical SQL before execution", pins[name]))
    require(hashes == {name: binary_sha(path) for name, path in bins.items()}, "binary changed")
    with local_cluster(local_bin.resolve()) as db, db.transaction(force_rollback=True):
        for sql in SETUP:
            db.execute(sql, prepare=True)
        require(db.execute("SELECT current_user,current_schema,current_setting('is_superuser')").fetchone()
                == ("probe_runner", "typed_probe", "off"), "wrong role or schema")
        for row in rows:
            row["native"] = native(db, row, row["sql"])
            for name in bins:
                if "canonical" in row[name]:
                    row[name]["nativeCanonical"] = native(db, row, row[name]["canonical"])
                    require(row[name]["nativeCanonical"] == row["native"], row)
            if "prior" in bins and "first" in bins and row["prior"]["status"] == "typed":
                require(row["prior"] == row["first"], ("prior typed result changed", row))
    for row, old in zip(rows, before["cases"]):
        for name in bins:
            if name == "prior" or old["first"]["status"] == "typed":
                require(row[name] == old["first"], ("historical drift", row))
    counts = {}
    for group in groups:
        cohort = [r for r in rows if r["group"] == group]
        counts[group] = {"sources": len(cohort), "nativeOK": sum(r["native"] == "00000" for r in cohort),
                         **{n: sum(r[n]["status"] == "typed" for r in cohort) for n in bins}}
    return dict(postgres=160015, setup=SETUP, call=CALL, store=STORE, pins=pins, sourceSha256=SOURCE,
                previousReportSha256=BASE_SHA, binaries=hashes, counts=counts, cases=rows)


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
