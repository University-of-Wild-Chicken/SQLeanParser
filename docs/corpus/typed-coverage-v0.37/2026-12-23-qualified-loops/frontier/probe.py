#!/usr/bin/env python3
"""A finite matrix of PL/pgSQL destinations in nested scopes on PostgreSQL 16.15."""
import argparse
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
from check_postgresql_grammar_cli import inventory, require, strict_json, validate_report


SETUP = [
    "CREATE ROLE probe_runner NOLOGIN",
    "CREATE SCHEMA typed_scope AUTHORIZATION probe_runner",
    "SET LOCAL ROLE probe_runner",
    "SET LOCAL search_path = typed_scope, pg_catalog",
    "CREATE TABLE cache(id int PRIMARY KEY, val int NOT NULL)",
    "INSERT INTO cache VALUES (1,0)",
]
CALL = "SELECT * FROM scope_probe()"
STORE = "SELECT id, val FROM cache ORDER BY id"
ABSENT = "SELECT to_regprocedure('scope_probe()') IS NULL"
HEAD = ("CREATE FUNCTION scope_probe() RETURNS TABLE (iv int,ov int,ix int,ox int) LANGUAGE plpgsql AS $$ "
        "<<src>> DECLARE v int := 10; r record; cur SCROLL CURSOR FOR SELECT 104 AS n; "
        "BEGIN SELECT 11 AS x INTO r; DECLARE v int := 20; r record; BEGIN SELECT 21 AS x INTO r; ")
TAIL = " RETURN QUERY SELECT v,src.v,r.x,src.r.x; END; END src $$"
DESTINATIONS = ("v", "src.v", "r.x", "src.r.x")
# Statement template, value written to the destination, final cache value.
TEMPLATES = {
    "assign": ("{dest} := 101;", 101, 0),
    "select": ("SELECT 102 INTO STRICT {dest};", 102, 0),
    "execute": ("EXECUTE 'SELECT $1 + 1' INTO STRICT {dest} USING 102;", 103, 0),
    "fetch": ("OPEN src.cur; FETCH FIRST FROM src.cur INTO {dest}; CLOSE src.cur;", 104, 0),
    "update": ("UPDATE cache SET val=105 WHERE id=1 RETURNING val INTO STRICT {dest};", 105, 105),
    "cte": ("WITH written AS (UPDATE cache SET val=106 WHERE id=1 RETURNING val) "
            "SELECT val INTO STRICT {dest} FROM written;", 106, 106),
    "diagnostics": ("PERFORM n FROM (VALUES (2),(4),(6)) AS q(n); "
                    "GET CURRENT DIAGNOSTICS {dest} = ROW_COUNT;", 3, 0),
    "stacked": ("BEGIN RAISE EXCEPTION '108'; EXCEPTION WHEN raise_exception THEN "
                "GET STACKED DIAGNOSTICS {dest} = MESSAGE_TEXT; END;", 108, 0),
    "dynamicFor": ("FOR {dest} IN EXECUTE 'SELECT $1' USING 109 LOOP NULL; END LOOP;", 109, 0),
    "foreach": ("FOREACH {dest} IN ARRAY ARRAY[110,111] LOOP NULL; END LOOP;", 111, 0),
}
SOURCE = "7949ce7f1e853cb14e41fc74a0224373639c5aadfe60911a02b74e8a940733b0"
PARSER = {
    "prior": "71bfb7ebe75cfff7684ef5555111b32f00a2e39283461edf3d6dab358b83340f",
    "first": "632d6336d4f12d529dfb2801796ea70ab890dccb613dbd25098897dcc166f741",
}
MISPLACED = {20, 24}
UNAVAILABLE = {"prior": {8, 12, 16, 28, 32, 36, 40}, "first": {8, 12, 16, 28, 32}}


def digest(value):
    data = json.dumps(value, sort_keys=True, separators=(",", ":")).encode()
    return sha256(data).hexdigest()


def cases():
    for group, (template, value, stored) in TEMPLATES.items():
        for index, target in enumerate(DESTINATIONS):
            expected = [20, 10, 21, 11]
            expected[index] = value
            sql = HEAD + template.format(dest=target) + TAIL
            yield dict(group=group, target=target, sql=sql, expected=expected, stored=stored)


def source_digest(rows):
    return digest([SETUP, CALL, STORE, ABSENT, rows])


def setup(db):
    for sql in SETUP:
        db.execute(sql, prepare=True)
    require(db.execute("SELECT current_user,current_schema,current_setting('is_superuser')").fetchone()
            == ("probe_runner", "typed_scope", "off"), "wrong role, schema or privilege")


def native(db, row, text):
    import psycopg
    with db.transaction(force_rollback=True):
        db.execute(text, prepare=True)
        try:
            returned = db.execute(CALL, prepare=True).fetchall()
        except psycopg.Error as e:
            outcome = dict(invoke=e.sqlstate, message=e.diag.message_primary, context=e.diag.context)
        else:
            stored = db.execute(STORE).fetchall()
            require(returned == [tuple(row["expected"])] and stored == [(1, row["stored"])],
                    (row["group"], row["target"], returned, stored))
            outcome = dict(invoke="00000", returned=returned, cache=stored)
    require(db.execute(ABSENT).fetchone() == (True,) and db.execute(STORE).fetchall() == [(1, 0)],
            ("rollback failed", text))
    return dict(create="00000", rollback=True, **outcome)


def binary_sha(path):
    h = sha256()
    with path.open("rb") as stream:
        for block in iter(lambda: stream.read(1 << 20), b""):
            h.update(block)
    return h.hexdigest()


def run(binary, mode, text):
    p = subprocess.run([binary, mode], text=True, input=text, capture_output=True, timeout=30,
                       env=dict(os.environ, LEAN_NUM_THREADS="1"))
    require(p.returncode in (0, 3) and not p.stderr, (mode, text, p.returncode, p.stderr))
    return p.returncode, strict_json(p.stdout)


def raw(binary, text, domain):
    code, reply = run(binary, "--postgres-grammar", text)
    require(code == 0, reply)
    validate_report(reply, text, family="CreateFunctionStmt", domain=domain)
    return dict(status=reply["status"], sha256=digest(reply))


def typed(binary, text):
    code, reply = run(binary, "--postgres-typed", text)
    require(reply["profile"] == "postgresql-16.15-typed-script" and reply["parseMode"] == "default", reply)
    if code:
        require(reply["status"] == "typed-unavailable", reply)
        return dict(status=reply["status"], exit=code, diagnostic=reply["diagnostic"])
    require(reply["status"] == "typed", reply)
    item, = reply["statements"]
    return dict(status="typed", canonical=item["canonical"], ast=item["ast"])


def split_evidence(body, case):
    """Retain the typed destination and the SQL expression that absorbed its last component."""
    node = body["body"]["next"]["body"]["next"]
    if case == 20:
        targets = node["targets"]
        item, = node["command"]["update"]["value"]["returning"]
    else:
        targets = node["dest"]["intoFields"]["targets"]
        query = node["tree"]["common"]["body"]["selectQuery"]["query"]
        item, = query["body"]["select"]["items"]
    expr = item["expr"]
    require(targets == [["src", "r"]] and (expr["qualifier"], expr["name"]) == ("val", "x"), node)
    return dict(constructor=node["constructor"], targets=targets, expression=expr)


def parse(binary, text, domain, case):
    split = None
    grammar = raw(binary, text, domain)
    result = typed(binary, text)
    if result["status"] == "typed":
        canonical = result["canonical"]
        require(typed(binary, canonical) == result, ("unstable typed replay", text))
        ast = result.pop("ast")
        body = ast["routine"]["definition"]["body"]["plpgsql"]["block"]
        require(body["constructor"] == "namedBlock" and body["label"] == "src", text)
        if case in MISPLACED:
            split = split_evidence(body, case)
        result.update(roundTrip=True, astSha256=digest(ast), canonicalRaw=raw(binary, canonical, domain))
    return dict(raw=grammar, **result), split


def compare(bins, local_bin):
    rows = list(cases())
    require(len({r["sql"] for r in rows}) == len(rows) == 40 and source_digest(rows) == SOURCE, "fixture drift")
    hashes = {name: binary_sha(p) for name, p in bins.items()}
    domain = inventory()
    for name, binary in bins.items():
        parsed = [parse(binary, row["sql"], domain, i) for i, row in enumerate(rows, 1)]
        # No emitted text reaches PostgreSQL until the entire ordered batch is reviewed.
        pin = digest([report for report, _ in parsed])
        require(pin == PARSER[name], ("unreviewed parser output", name, pin))
        for i, (row, (report, split)) in enumerate(zip(rows, parsed, strict=True), 1):
            require((report["status"] == "typed-unavailable") == (i in UNAVAILABLE[name]), (name, i))
            row["case"] = i
            if split:
                report["misplacedField"] = split
            row[name] = report
    require(hashes == {name: binary_sha(p) for name, p in bins.items()}, "binary changed")
    require([r["case"] for r in rows if r["first"] != r["prior"]] == [36, 40], "unexpected parser delta")
    with local_cluster(local_bin.resolve()) as db, db.transaction(force_rollback=True):
        setup(db)
        for row in rows:
            original = native(db, row, row["sql"])
            require(original["invoke"] == "00000", ("native failure", row["case"], original))
            row["native"] = original
            for name in bins:
                report = row[name]
                if report["status"] != "typed":
                    continue
                outcome = native(db, row, report["canonical"])
                if row["case"] in MISPLACED:
                    require(outcome["invoke"] == "42P01" and
                            outcome["message"] == 'missing FROM-clause entry for table "val"', outcome)
                else:
                    require(outcome == original, ("native replay changed", name, row["case"], outcome))
                report["nativeCanonical"] = outcome
    counts = {}
    for name in bins:
        parsed = [r[name] for r in rows if r[name]["status"] == "typed"]
        succeeded = sum(r["nativeCanonical"]["invoke"] == "00000" for r in parsed)
        counts[name] = dict(raw=len(rows), typed=len(parsed), typedUnavailable=len(rows)-len(parsed),
                            exactRoundTrip=sum(r["roundTrip"] for r in parsed), nativeReplay=succeeded,
                            canonicalInvokeErrors=len(parsed)-succeeded)
    return dict(postgres=160015, binaries=hashes, sourceSha256=SOURCE, reportSha256=PARSER, setup=SETUP,
                call=CALL, store=STORE, rollbackCheck=ABSENT, destinations=DESTINATIONS,
                nativeOriginals=len(rows), counts=counts, cases=rows)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for arg in ("prior", "first", "local-bin", "output"):
        parser.add_argument("--" + arg, type=Path, required=True)
    args = parser.parse_args()
    result = compare({"prior": args.prior.resolve(), "first": args.first.resolve()}, args.local_bin)
    args.output.write_text(json.dumps(result, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    print(result["counts"])


if __name__ == "__main__":
    main()
