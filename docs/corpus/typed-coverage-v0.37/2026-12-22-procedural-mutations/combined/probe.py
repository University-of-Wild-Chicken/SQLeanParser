#!/usr/bin/env python3
"""Measure typed PostgreSQL 16.15 mutations embedded in SQL and PL/pgSQL.

Replay from a checkout with --prior EXE --first EXE --local-bin PG_BIN
--output report.json. Only the reviewed SQL and matching canonical spellings
are executed in a private local cluster. Static judgments are scored separately.
"""
import argparse
from collections import Counter
from copy import deepcopy
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = next(p for p in HERE.parents if (p / "scripts/check_initial_database_transitions_cli.py").is_file())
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
    "CREATE TABLE observed(x int NOT NULL, y int NOT NULL)",
]
STORE = "SELECT id,(c).x,(a[1]).x,array_lower(a,1),array_upper(a,1) FROM dst"
INITIAL = [(1, None, None, None, None)]
COMMANDS = {
    "update": "UPDATE dst SET ",
    "upsert": "INSERT INTO dst(id) VALUES (1) ON CONFLICT(id) DO UPDATE SET ",
}
WRITES = {
    "wholeColumns": "c = ROW(2), a = ARRAY[ROW(3)::cell]",
    "separateFields": "c.x=2, a[1].x=3",
    "groupRow": "(c.x,a[1].x) = ROW(2,3)",
    "groupSelect": "(c.x,a[1].x) = (SELECT 2,3)",
}
FUNCTION = "CREATE FUNCTION mutation_probe() RETURNS TABLE (vx int,vy int) LANGUAGE "
WRAPPERS = {
    "direct": "{}",
    "atomic": FUNCTION + "SQL BEGIN ATOMIC {}; END",
    "quoted": FUNCTION + "SQL AS $$ {} $$",
    "returnQuery": FUNCTION + "plpgsql AS $$ BEGIN RETURN QUERY {}; END $$",
    "functionInto": FUNCTION + "plpgsql AS $$ BEGIN {} INTO STRICT vx,vy; RETURN NEXT; END $$",
    "doInto": ("DO $$ DECLARE vx integer; vy integer; BEGIN {} INTO STRICT vx,vy; "
               "INSERT INTO observed VALUES(vx,vy); END $$"),
}
# Ordered SQL, canonical SQL (null for misses), AST and diagnostic vectors.
# A changed spelling must be reviewed before it can be sent to PostgreSQL.
SOURCE = "ef62073db91fd6dc9cb817b8f586f7597822a13c681ac7048940a4f66884c3c7"
PRIOR = {
    "canonical": "413bccb79dcc09a317de66cb5f7250a72aa843ee385b1c340798da7ef817315c",
    "ast": "9079973e2246968c9c9ffc3ab6137db2445ab2e53377bf00c1bcf71c855df9db",
    "diagnostic": "afdbb67f3ed229a50b1a210124b1c74f6979a34f55b39b24c68eedea667ebe36",
}

FIRST = {
    "canonical": "298ee1c75a01ba64131ac16b426e4ccdd5d89fd9230661b238f22c4f083023f6",
    "ast": "235e0f0ecdf37e30900fe6fd78358fdd4578a021862e4198ef2164b79a19f2b1",
    "diagnostic": "e57c8b62fd90783b44d60fb7c085dbe9cf5f06aaad2721509f33e6b16a773035",
}
PINS = {"prior": PRIOR, "first": FIRST}
BASE = ROOT / "docs/corpus/typed-coverage-v0.37/2026-12-22-copy-and-signatures/combined/results.json"
BASE_SHA = "df6705dade2a1ac51bd5a2e7388129480b4a878d6e5ec3dd653eb301d08f0b79"
SETUP_SHA = "9b5ef0001e8bd3f1105b3c24f76c14a157ba86e54c424daf185488e73e858a4d"


def text_digest(text):
    return sha256(text.encode()).hexdigest()


def digest(value):
    return sha256(json.dumps(value, separators=(",", ":"), sort_keys=True).encode()).hexdigest()


def cases():
    for command, start in COMMANDS.items():
        for assignment, target in WRITES.items():
            mutation = start + target + " RETURNING (c).x,(a[1]).x"
            bodies = {"returning": mutation}
            if command == "update" and assignment == "wholeColumns":
                bodies["select"] = "SELECT 2,3"
                bodies["readCte"] = "WITH changed(u,v) AS (SELECT 2,3) SELECT u,v FROM changed"
            bodies["writeCte"] = "WITH changed(u,v) AS (" + mutation + ") SELECT u,v FROM changed"
            for flow, body in bodies.items():
                read = flow in {"select", "readCte"}
                for wrapper, template in WRAPPERS.items():
                    yield dict(command="select" if read else command, assignment=None if read else assignment,
                               flow=flow, wrapper=wrapper, sql=template.format(body))


def native(db, case, text):
    """Execute each function, capture DO outputs, and check both writes and rollback."""
    wrapper = case["wrapper"]
    with db.transaction(force_rollback=True):
        cursor = db.execute(text, prepare=True)
        if wrapper == "doInto":
            cursor = db.execute("SELECT x,y FROM observed")
        elif wrapper != "direct":
            cursor = db.execute("SELECT * FROM mutation_probe()")
        require(cursor.fetchall() == [(2, 3)], ("output", text))
        expected = INITIAL if case["command"] == "select" else [(1, 2, 3, 1, 1)]
        require(db.execute(STORE).fetchall() == expected, ("storage", text))
    require(db.execute(STORE).fetchall() == INITIAL and db.execute(
        "SELECT to_regprocedure('mutation_probe()') IS NULL AND NOT EXISTS (TABLE observed)"
    ).fetchone() == (True,), ("rollback", text))
    return "00000"


def typed(binary, sql):
    result = subprocess.run([binary, "--postgres-typed"], input=sql, text=True, capture_output=True, timeout=30)
    require(result.returncode in (0, 3) and not result.stderr, (sql, result.stderr))
    report = strict_json(result.stdout)
    require((report["status"] == "typed") == (result.returncode == 0)
            and report["profile"] == "postgresql-16.15-typed-script" and report["parseMode"] == "default", report)
    if result.returncode:
        require(report["status"] == "typed-unavailable" and "in PL/pgSQL" in report["diagnostic"], report)
        return dict(status=report["status"], exit=result.returncode, diagnostic=report["diagnostic"])
    statement, = report["statements"]
    return dict(status="typed", ast=statement["ast"], canonical=statement["canonical"])


def payload(command):
    """Simple SQL routine clauses and top-level commands use different field labels."""
    (tag, envelope), = command.items()
    node, = envelope.values()
    return tag, node


def same_tree(tree, direct):
    """Check every embedded written command against the corresponding direct SQL.

    A compact direct statement stores names instead of target paths and uses
    a shorter conflict representation. Expand only the forms in this probe.
    """
    tag, cmd = payload(direct)
    if tag == "mutationTree":
        require(tree == cmd, ("mutation tree drift", tree, cmd))
        return
    if tag == "withStatement":
        binding, = cmd["bindings"]
        common = tree["common"]
        (header, write), = common["bindings"]
        require(header == dict(columns=binding["columns"], name=binding["name"], materialized=binding["materialized"],
                               cycle=None, search=None) and common["recursive"] == cmd["recursive"] and
                common["body"] == dict(selectQuery=dict(query=cmd["body"]["query"]["value"], intoTarget=None)), tree)
        same_tree(write, binding["body"])
        return
    target = dict(path=[cmd["table"]], alias=cmd["alias"], inheritance="descendants")
    require(cmd["schema"] is None, cmd)

    def assignments(xs):
        return [dict(single=dict(target=dict(name=x["column"], steps=[]), value=x["value"])) for x in xs]

    if tag == "update":
        require(tree == dict(update=dict(target=target, assignments=assignments(cmd["assignments"]),
                                         filter=cmd["whereClause"], source=cmd["fromSource"],
                                         returning=cmd["returning"])), tree)
        return
    require(tag == "insert", tag)
    conflict = cmd["onConflict"]
    update = conflict["action"]["update"]
    keys = [dict(term=dict(column=dict(name=n)), collation=None, descending=None, nullsFirst=None,
                 opclass=None, parameters=[]) for n in conflict["target"]["columns"]["names"]]
    expected = dict(columns=[dict(name=n, steps=[]) for n in cmd["columns"]], target=target,
                    overriding=cmd["overriding"], returning=cmd["returning"], source=cmd["source"],
                    intoTarget=None,
                    conflict=[dict(index=dict(keys=keys, predicate=conflict["inferencePredicate"])),
                              dict(update=dict(assignments=assignments(update["assignments"]),
                                               predicate=update["whereClause"]))])
    require(tree == dict(insert=dict(command=expected)), tree)


def body_tag(wrapper, ast, direct):
    """Require typed inner commands even when the outer object is a routine."""
    outer, = ast
    if wrapper == "direct":
        return outer
    if wrapper in {"atomic", "quoted"}:
        if outer == "routine":
            body = ast["routine"]["definition"]["body"]
            kind, = body
            require(kind in {wrapper, wrapper + "Commands"}, kind)
            command, = body[kind]["commands"]
            require(payload(command) == payload(direct["ast"]), ("embedded SQL drift", command))
        else:
            require(outer == wrapper + "Routine", outer)
            command, = ast[outer]["commands"]
            if wrapper == "atomic":
                command = command["command"]["statement"]
            require(command == direct["ast"], ("embedded mutation drift", command))
        label, = command
        return label
    if wrapper == "doInto":
        block = ast["doBlock"]["body"]["body"]
    else:
        block = ast["routine"]["definition"]["body"]["plpgsql"]["block"]
    tag = block["constructor"]
    if tag == "mutationRows":
        same_tree(block["tree"], direct["ast"])
        expected = ("returnRows" if wrapper == "returnQuery"
                    else dict(into=dict(strict=True, targets=["vx", "vy"])))
        continuation = {"returnQuery": "done", "doInto": "mutation", "functionInto": "returnNextOutputs"}
        require(block["dest"] == expected and block["next"]["constructor"] == continuation[wrapper],
                ("procedural destination", block))
    elif tag == "writeTree":
        require(block["command"] == direct["ast"]["mutationTree"]["program"]
                and block["into"] == [True, [["vx", None], ["vy", None]]], ("mutation targets", block))
    elif tag == "mutation":
        require(payload(block["command"]) == payload(direct["ast"])
                and block["into"] == [True, ["vx", "vy"]], ("whole columns", block))
    else:
        query = direct["ast"]["query"]["query"]
        if tag == "selectInto":
            require(block["values"] == [i["expr"] for i in query["body"]["select"]["items"]], block)
        else:
            require(tag in {"returnRows", "intoRows"} and block["query"] == query, block)
        if tag != "returnRows":
            require(block["strict"] and block["targets"] == ["vx", "vy"], block)
    return tag


def evaluate(db, binary, case, source, direct):
    if source["status"] != "typed":
        return source
    form = source["canonical"]
    replay = typed(binary, form)
    require(replay.get("canonical") == form, ("unstable canonical SQL", form))
    original = source["ast"]
    rendered = replay["ast"]
    label = body_tag(case["wrapper"], original, direct)
    exact = original == rendered
    if not exact:
        # The general quoted routine retains the original AS string in
        # addition to its typed command. Verify the precise string change
        # and compare every other field, including nested assignments.
        require(case["wrapper"] == "quoted" and "quotedRoutine" in original, case)
        adjusted = deepcopy(original)
        value = adjusted["quotedRoutine"]["definition"]["clauses"][1]["source"]["value"]
        require(value == {"first": case["sql"].split("$$")[1], "second": None}, value)
        value["first"] = direct["canonical"].removesuffix(";")
        require(adjusted == rendered, ("change beyond AS source text", form))
    return dict(status="typed", canonical=form, canonicalSqlSha256=text_digest(form),
                astTag=next(iter(original)), bodyTag=label,
                astSha256=digest(original), canonicalAstSha256=digest(rendered), roundTrip=exact,
                quotedSourceOnly=not exact, canonicalNative=native(db, case, form))


def compare(binaries, bins):
    def identities():
        return {key: sha256(path.read_bytes()).hexdigest() for key, path in binaries.items()}

    before = identities()
    rows = list(cases())
    require(len(rows) == 108 and digest([r["sql"] for r in rows]) == SOURCE, "unreviewed source SQL")
    require(digest(SETUP) == SETUP_SHA, "unreviewed native setup")
    previous = BASE.read_bytes()
    require(sha256(previous).hexdigest() == BASE_SHA, "changed previous checkpoint")
    controls = strict_json(previous.decode())["cases"]
    for row, old in zip(rows, controls, strict=True):
        require(all(old[k] == v for k, v in row.items()) and old["native"] == "00000", row)
        row["sqlSha256"] = text_digest(row["sql"])
    parsed = {}
    for key, binary in binaries.items():
        parsed[key] = [typed(binary, row["sql"]) for row in rows]
        for field, pin in PINS[key].items():
            require(digest([r.get(field) for r in parsed[key]]) == pin, ("unreviewed result", key, field))
        for item, old in zip(parsed[key], controls, strict=True):
            expected = old["first"]
            if expected["status"] == "typed":
                require(item["canonical"] == expected["canonical"] and digest(item["ast"]) == expected["astSha256"],
                        ("previous success changed", key, old["sql"]))
            elif key == "prior":
                require(item == expected, ("different previous gap", old["sql"]))
            else:
                require(item["status"] == "typed", ("still missing", old["sql"]))
    with local_cluster(bins.resolve()) as db, db.transaction(force_rollback=True):
        version = db.info.server_version
        require(version == 160015, version)
        for command in SETUP:
            db.execute(command, prepare=True)
        require(db.execute("SELECT current_user,current_schema").fetchone() ==
                ("probe_runner", "typed_probe"), "unexpected role or namespace")
        direct = {}
        for index, row in enumerate(rows):
            row["native"] = native(db, row, row["sql"])
            for key, binary in binaries.items():
                item = parsed[key][index]
                if row["wrapper"] == "direct":
                    direct[key] = item
                row[key] = evaluate(db, binary, row, item, direct[key])
                expected = controls[index]["first"]
                if expected["status"] == "typed":
                    require(all(row[key][k] == v for k, v in expected.items()), ("changed replay", key, index))
                elif key == "first":
                    require(row[key]["bodyTag"] == "mutationRows" and row[key]["roundTrip"], (key, index))
    require(identities() == before, "parser changed during replay")
    counts = {k: dict(Counter(row[k]["status"] for row in rows)) for k in binaries}
    matches = {k: sum(row[k].get("canonicalNative") == "00000" for row in rows) for k in binaries}
    exact = {k: sum(row[k].get("roundTrip", False) for row in rows) for k in binaries}
    for key in binaries:
        expected = {"typed": 70, "typed-unavailable": 38} if key == "prior" else {"typed": 108}
        require(counts[key] == expected and matches[key] == expected["typed"] and
                exact[key] == matches[key] - 12, ("unexpected outcome", key, counts, matches, exact))
    return {
        "scope": "16 mutations and two read controls by six wrappers. No static verdict is scored.",
        "serverVersionNum": version, "nativeSetup": SETUP, "previousReportSha256": BASE_SHA,
        "orderedSqlSha256": SOURCE, "inventorySha256": {k: PINS[k] for k in binaries},
        "nativeMode": "Rollback per spelling. Require (2,3), unchanged controls and exact mutation fields.",
        "binarySha256": before, "probeSha256": sha256(Path(__file__).read_bytes()).hexdigest(),
        "nativeCounts": dict(Counter(row["native"] for row in rows)),
        "typedCounts": counts, "canonicalNativeRoundTrips": exact, "canonicalNativeMatches": matches,
        "quotedSourceOnly": {k: matches[k] - exact[k] for k in binaries},
        "cases": rows,
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for flag in ("--prior", "--first", "--local-bin", "--output"):
        parser.add_argument(flag, type=Path, required=True)
    args = parser.parse_args()
    result = compare({"prior": args.prior.resolve(), "first": args.first.resolve()}, args.local_bin)
    args.output.write_text(json.dumps(result, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
    print(result["nativeCounts"], result["typedCounts"], result["canonicalNativeRoundTrips"],
          result["canonicalNativeMatches"], result["quotedSourceOnly"])


if __name__ == "__main__":
    main()
