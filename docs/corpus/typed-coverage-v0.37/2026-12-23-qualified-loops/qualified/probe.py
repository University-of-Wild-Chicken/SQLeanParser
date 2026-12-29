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
BASE = ROOT / "docs/corpus/typed-coverage-v0.37/2026-12-23-record-loops/next/results.json"
BASE_SHA = "d50e631b30b01067cd6ab140bd187ff12bf4e3f7b3e17f61fefd05c8473926da"
SOURCE = "8c383cfa2804faf84f35a6fa90b6dae31faf31911f7f547621ef95e09309854b"
# Ordered AST digests, canonical SQL and failure diagnostics. Verify before execution.
PINS = {
    "prior": "a1fe897fe79b177959697f497e993844c8ee315564bf9ef1848bb9a979fa3e31",
    "first": "7f0ffc24a8fdcb3e17d08b93799b17445d327bf8ac857e0852e5f57c3d204f9a",
}


def cases():
    for source, query in QUERIES.items():
        for wrapper, template in TEMPLATES.items():
            for qualified in (False, True):
                sql = HEAD + template.format(sql=query, q="src." if qualified else "") + TAIL
                yield dict(source=source, wrapper=wrapper, qualified=qualified, sql=sql)


# Adjacent controls have fixed read-only operands and run in the same transaction sandbox.
def adjacent():
    emit = " LOOP vx:=r.x; vy:=r.y; RETURN NEXT; END LOOP;"
    emit_outer = " LOOP vx:=src.r.x; vy:=src.r.y; RETURN NEXT; END LOOP;"
    cur = "cur CURSOR (v int) FOR SELECT v AS x,v+1 AS y; BEGIN FOR r IN "
    shadow = ("cur CURSOR FOR SELECT 2 AS x,3 AS y; BEGIN "
              "DECLARE cur CURSOR FOR SELECT 8 AS x,9 AS y; BEGIN FOR r IN ")
    scalar = "r record; BEGIN SELECT 0 AS x,0 AS y INTO r; "
    fields = scalar + "FOR "
    nested = scalar + "DECLARE r record; BEGIN SELECT 8 AS x,9 AS y INTO r; FOR "
    examples = [
        ("cursorArgument", cur + "cur(2)" + emit),
        ("qualifiedArgument", cur + "src.cur(2)" + emit),
        ("namedArgument", cur + "src.cur(v:=2)" + emit),
        ("dottedName", '"src.cur" CURSOR FOR SELECT 2 AS x,3 AS y; BEGIN FOR r IN "src.cur"' + emit),
        ("shadowInner", shadow + "cur" + emit + " END;"),
        ("shadowOuter", shadow + "src.cur" + emit + " END;"),
        ("mixedFirst", fields + "src.r.x,vy IN SELECT 2,3 LOOP vx:=r.x; RETURN NEXT; END LOOP;"),
        ("mixedLast", fields + "vx,src.r.y IN SELECT 2,3 LOOP vy:=r.y; RETURN NEXT; END LOOP;"),
        ("mixedFields", fields + "src.r.x,r.y IN SELECT 2,3" + emit),
        ("innerFieldWrite", nested + "r.x,r.y IN SELECT 2,3" + emit_outer + " END;"),
        ("outerFieldWrite", nested + "src.r.x,src.r.y IN SELECT 2,3" + emit_outer + " END;"),
        ("innerFieldRead", nested + "src.r.x,src.r.y IN SELECT 2,3" + emit + " END;"),
        ("array", scalar + "FOREACH r.x IN ARRAY ARRAY[2] LOOP vx:=r.x; vy:=3; RETURN NEXT; END LOOP;"),
        ("qualifiedArray", scalar + "FOREACH src.r.x IN ARRAY ARRAY[2] LOOP vx:=r.x; vy:=3; RETURN NEXT; END LOOP;"),
        ("qualifiedRange", "lo int:=2; hi int:=2; BEGIN FOR i IN src.lo .. src.hi LOOP vx:=i; vy:=i+1; RETURN NEXT; END LOOP;"),
        ("quotedBlock", '"C.Q" CURSOR FOR SELECT 2 AS x,3 AS y; BEGIN FOR r IN "A.B"."C.Q"' + emit),
    ]
    for name, body in examples:
        text = HEAD + body + TAIL
        if name == "quotedBlock":
            text = text.replace("<<src>>", '<<"A.B">>').replace("END src", 'END "A.B"')
        expected = {"shadowInner": (8, 9), "innerFieldRead": (8, 9), "innerFieldWrite": (0, 0)}.get(name, (2, 3))
        yield dict(wrapper=name, source="read", sql=text, expected=expected)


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


def shape(row, ast, trees):
    """Check the declaring block, loop label and individual path components."""
    wrapper = row["wrapper"]
    block = ast["routine"]["definition"]["body"]["plpgsql"]["block"]
    scope = "A.B" if wrapper == "quotedBlock" else "src"
    require(block["constructor"] == "namedBlock" and block["label"] == scope, block)
    body = block["body"]
    while body["constructor"] in {"intoRows", "declared"}:
        body = body["next"] if body["constructor"] == "intoRows" else body["body"]
    tag = body["constructor"]
    if row["group"] == "original":
        if wrapper == "fieldFor":
            expected = "forQualifiedRows" if row["qualified"] else "forRows"
            require(tag == expected and body["label"] == "emit_loop", body)
            if row["qualified"]:
                require(body["targets"] == [dict(blockName="src", name="r", field=n) for n in ("x", "y")], body)
            source = body["source"]
        else:
            if wrapper == "cursorFor":
                expected = "forQualifiedCursor" if row["qualified"] else "forCursor"
                require(tag == expected and body["label"] == "emit_loop" and body["recordName"] == "r", body)
            else:
                require(tag == ("qualifiedCursor" if row["qualified"] else "cursorAction"), body)
            declaration, = block["decls"]
            source = declaration.get("cursorStatement", {}).get("source")
        if row["source"] in {"groupedUpdate", "fieldUpsert"}:
            require(source["mutationRows"]["tree"] == trees[row["source"]]["mutationTree"]["program"],
                    ("different standalone and procedural trees", row["sql"]))
    if tag == "forQualifiedCursor":
        require(body["blockName"] == scope and body["cursor"] == ("C.Q" if scope == "A.B" else "cur"), body)
    if wrapper == "dottedName":
        require(tag == "forCursor" and body["cursor"] == "src.cur", body)
    if wrapper == "namedArgument":
        actual, = body["actuals"]
        require(actual["name"] == "v" and actual["spelling"] == "assignment", actual)
    if wrapper == "qualifiedRange":
        require(tag == "forRange", body)
    return tag


def parse(binary, row, domain, trees):
    sql = row["sql"]
    grammar = raw(binary, sql, domain)
    result = typed(binary, sql)
    if result["status"] == "typed":
        canonical = result["canonical"]
        require(typed(binary, canonical) == result, ("unstable replay", sql))
        ast = result.pop("ast")
        result.update(roundTrip=True, astSha256=digest(ast), tag=shape(row, ast, trees),
                      canonicalRaw=raw(binary, canonical, domain))
    result["raw"] = grammar
    return result


def interpret(binary, rows, domain):
    """Check the original four SQL operands before examining their PL/pgSQL context."""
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


def native(db, row, sql):
    """Execute a reviewed function and check the returned row and exact changes before rollback."""
    with db.transaction(force_rollback=True):
        db.execute(sql, prepare=True)
        result = db.execute(CALL, prepare=True).fetchall()
        after = db.execute(STORE).fetchall()
        require(result == [row.get("expected", (2, 3))], ("unexpected result", sql, result))
        expected = INITIAL if row["source"] == "read" else [(1, 2, 3, 1, 1)]
        require(after == expected, ("unexpected stored values", sql, after))
    require(db.execute(STORE).fetchall() == INITIAL and db.execute(ABSENT).fetchone() == (True,), ("rollback", sql))
    return dict(create="00000", invoke="00000", returned=result, stored=after, rollback=True)


def compare(bins, local_bin):
    historical = BASE.read_bytes()
    require(sha256(historical).hexdigest() == BASE_SHA, "previous evidence drift")
    before = strict_json(historical.decode("utf-8"))
    original = list(cases())
    require(len(original) == len(before["cases"]) == 24, "original corpus size")
    for row, old in zip(original, before["cases"], strict=True):
        require(all(old[k] == v for k, v in row.items()), "original inputs changed")
    rows = [dict(r, group="original") for r in original] + [dict(r, group="adjacent") for r in adjacent()]
    require(len({r["sql"] for r in rows}) == len(rows) == 40 and source_digest(rows) == SOURCE, "fixture drift")
    domain = inventory()
    hashes = {k: binary_sha(p) for k, p in bins.items()}
    for name, path in bins.items():
        direct, reports = interpret(path, rows, domain)
        require(direct == before["standaloneBoth"], "standalone SQL drift")
        pin = digest([[r.get("astSha256"), r.get("canonical"), r.get("diagnostic")] for r in reports])
        require(pin == PINS[name], ("review the generated SQL before execution", name, pin))
        for row, report in zip(rows, reports, strict=True):
            row[name] = report
    require(hashes == {k: binary_sha(p) for k, p in bins.items()}, "binary changed")
    if "prior" in bins and "first" in bins:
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
            result = native(db, row, row["sql"])
            row["native"] = result
            for name in bins:
                if "canonical" in row[name]:
                    replay = native(db, row, row[name]["canonical"])
                    require(replay == result, ("native drift", row["sql"]))
                    row[name]["nativeCanonical"] = replay
    for row, old in zip(rows, before["cases"]):
        require(digest(row["native"]) == digest(old["native"]), "historical native outcome drift")
        for name in bins:
            require(row[name]["raw"] == old["first"]["raw"], "historical grammar drift")
            if name == "prior" or old["first"]["status"] == "typed":
                require(digest(row[name]) == digest(old["first"]), ("historical typed drift", row["sql"]))
    counts = {}
    for group in ("original", "adjacent"):
        cohort = [r for r in rows if r["group"] == group]
        counts[group] = dict(native=len(cohort), raw=len(cohort),
                             **{n: sum(r[n]["status"] == "typed" for r in cohort) for n in bins})
    return dict(postgres=160015, setup=SETUP, call=CALL, store=STORE, initial=INITIAL, pins=PINS,
                sourceSha256=SOURCE, previousReportSha256=BASE_SHA, binaries=hashes, counts=counts,
                queries=QUERIES, standalone=before["standaloneBoth"], cases=rows)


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
