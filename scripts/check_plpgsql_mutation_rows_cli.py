#!/usr/bin/env python3
"""Check mutation body judgments, creation and invocation with PostgreSQL 16.15."""
import argparse
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

import psycopg

from check_assurance_cli import EXE, EXIT_CODES, ROOT
from check_definition_prerequisites_cli import code, digest
from check_initial_database_transitions_cli import local_cluster
from check_postgresql_grammar_cli import require, strict_json

FROZEN = ROOT / "docs/corpus/typed-coverage-v0.37/2026-12-22-copy-and-signatures/combined/results.json"
SOURCE = "193b4bb5bcbfc2c317af157a445a9c2c4835a29966e710b0436bb035c16bd08b"
CANONICAL = "100e76846d983bff031783e1c6a5f9b5e28251dda702d960116846c2125429a7"
TREES = "70bfb1346140f8a2f600f91248d380e4f75a13c81b50b2ee6740996791d8a784"
START = [
    "CREATE ROLE probe_runner NOLOGIN",
    "CREATE SCHEMA typed_probe AUTHORIZATION probe_runner",
    "CREATE SCHEMA empty_probe AUTHORIZATION probe_runner",
    "SET LOCAL ROLE probe_runner",
    "SET LOCAL search_path = typed_probe, pg_catalog",
    "CREATE TYPE cell AS (x int)",
    "CREATE TABLE dst(id int PRIMARY KEY, c cell, a cell[])",
    "INSERT INTO dst(id) VALUES (1)",
    "CREATE TABLE observed(x int NOT NULL, y int NOT NULL)",
]
STORE = "SELECT id,(c).x,(a[1]).x,array_lower(a,1),array_upper(a,1) FROM dst"
BEFORE = [(1, None, None, None, None)]
EMPTY = dict(tables=[])
OLD = "relation_binding"
MISSING = "postgresql.42P01"
MISMATCH = "postgresql.42804"


def cases():
    require(sha256(FROZEN.read_bytes()).hexdigest() ==
            "df6705dade2a1ac51bd5a2e7388129480b4a878d6e5ec3dd653eb301d08f0b79", "combined probe changed")
    selected = [c for c in json.loads(FROZEN.read_text())["cases"]
                if c["command"] != "select" and c["wrapper"] in {"doInto", "returnQuery", "functionInto"}]
    require(len(selected) == 48 and digest([c["sql"] for c in selected]) == SOURCE, "unreviewed mutation")
    return selected


def inventory(db):
    def descriptor(name):
        columns = db.execute("""
            SELECT attname, format_type(atttypid,atttypmod), NOT attnotnull
            FROM pg_attribute WHERE attrelid=%s::regclass AND attnum>0 AND NOT attisdropped ORDER BY attnum
        """, (name,)).fetchall()
        return dict(schema="typed_probe", name=name, exposeUnqualified=True,
                    columns=[dict(name=n, type=t, nullable=b) for n, t, b in columns])
    target, sink, cell = map(descriptor, ["dst", "observed", "cell"])
    require(db.execute("""SELECT current_user,current_schema,indkey::text
        FROM pg_index WHERE indrelid='dst'::regclass AND indisprimary AND indimmediate
          AND indisvalid AND indpred IS NULL""").fetchall() == [("probe_runner", "typed_probe", "1")],
        "unexpected effective schema, user or key")
    target["primaryKey"] = [target["columns"][0]["name"]]
    require([c["type"] for t in [target, sink, cell] for c in t["columns"]] ==
            ["integer", "cell", "cell[]", "integer", "integer", "integer"], "wrong descriptors")
    return dict(tables=[target, sink], plpgsqlCompositeTypes=[cell])


def observe(db, case, sql, expected):
    created = False
    inline = case["wrapper"] == "doInto"
    try:
        with db.transaction(force_rollback=True):
            if expected == "42P01":
                db.execute("SET LOCAL search_path = empty_probe, pg_catalog")
            if expected == "P0003":
                db.execute("INSERT INTO dst(id) VALUES(2)")
            db.execute(sql, prepare=True)
            if inline:
                values = db.execute("SELECT * FROM observed").fetchall()
            else:
                created = True
                values = db.execute("SELECT * FROM mutation_probe()").fetchall()
            require(expected == "00000" and values == [(2, 3)] and
                    db.execute(STORE).fetchall() == [(1, 2, 3, 1, 1)], ("observed data", sql, expected, values))
    except psycopg.Error as error:
        require((inline or created) and error.sqlstate == expected, ("creation or execution", sql, expected, error))
    require(db.execute(STORE).fetchall() == BEFORE and db.execute(
        "SELECT to_regprocedure('mutation_probe()') IS NULL AND NOT EXISTS (TABLE observed)"
    ).fetchone() == (True,), "escaped rollback")


def invoke(binary, path, sql, tier=None):
    command = [binary, "--assurance", tier] if tier else [binary, "--postgres-typed"]
    result = subprocess.run([*command, "--schema", path], input=sql, text=True, capture_output=True, timeout=30)
    reply = strict_json(result.stdout)
    expected = EXIT_CODES[reply["status"]] if tier else {"typed": 0, "typed-unavailable": 3}[reply["status"]]
    require(result.returncode == expected and not result.stderr, (sql, result))
    return reply


def split(entry, case):
    row = entry["static"].copy()
    if case["wrapper"] == "doInto":
        compilation = row.pop("inlineCompilation")
        require(compilation["stage"] == "plpgsql-inline-compilation" and compilation["status"] == "valid"
                and compilation["source"], ("inline compilation", compilation))
        return row, None
    body = row.pop("bodyAssurance")
    require(row["stage"] == "plpgsql-creation" and body["stage"] == "plpgsql-body", row)
    return body, row


def direct(binary, path, text, body, creation):
    for tier in ["contract", "checked"]:
        expected = body.copy()
        if creation:
            expected["creationAssurance"] = creation
        if tier == "checked":
            expected.update(assurance="executable", status={
                "valid": "checked", "invalid": "rejected", "unsupported": "unsupported"}[body["status"]])
            if body["status"] == "valid":
                expected.update(evidence="checker-acceptance", typePrecision="family")
            if creation:
                expected["creationAssurance"] = dict(creation, assurance="executable")
                if creation["status"] == "valid":
                    expected["creationAssurance"].update(status="checked", typePrecision="family",
                                                        evidence="checker-acceptance")
        actual = invoke(binary, path, text, tier)
        require(actual == expected, ("direct", tier, text, actual, expected))


def pair(binary, path, case, entry, both=True, baseline=False):
    from check_plpgsql_creation_actions_cli import check_registration
    form = entry["canonical"]
    original = split(entry, case)
    if original[1] is not None:
        if baseline:
            require(original[1]["status"] == "unsupported" and
                    code(original[1]) == "plpgsql.creation_catalog", original[1])
        else:
            check_registration(binary, path, case["sql"], original[1])
    rerun, = invoke(binary, path, form)["statements"]
    require(form == rerun["canonical"] and entry["ast"] == rerun["ast"] and original == split(rerun, case),
            ("canonical drift", case["sql"]))
    if both:
        for sql in (case["sql"], form):
            direct(binary, path, sql, *original)
    return original[0]


def receipt(case, body):
    info = body["mutationRows"]
    cte = case["flow"] == "writeCte"
    route = {"returnQuery": dict(kind="returnQuery"), "functionInto": dict(kind="returnNext", strict=True),
             "doInto": dict(kind="insert", strict=True, table="observed", schema=None)}[case["wrapper"]]
    require(info == dict(target=["dst"], command=case["command"], destination=route, locals=["vx", "vy"],
                         cte="changed" if cte else None, aliases=["u", "v"] if cte else None,
                         returned=["x", "x"], projected=["u", "v"] if cte else ["x", "x"],
                         types=["int32", "int32"], leafWrites=2), ("binding", info))
    require(body["stage"] == "plpgsql-body" and body["status"] == "valid"
            and body["evidence"] == "declarative-derivation" and body["externalConditions"]
            and body["outputColumns"] == body["outputCollations"] == []
            and "catalogUnchanged" not in body and "outputCatalog" not in body, body)
    if case["wrapper"] != "doInto":
        require(body["routineOutputColumns"] == [dict(name=n, type="int32", nullable=True)
                                                for n in ("vx", "vy")], body)


def check(args, path, db, env, inputs):
    path.write_text(json.dumps(env))
    prior = args.baseline
    entries = []
    for case in inputs:
        record = invoke(args.binary, path, case["sql"])
        if prior and case["prior"]["status"] == "typed-unavailable":
            require(record["status"] == "typed-unavailable" and record["diagnostic"] == case["prior"]["diagnostic"],
                    ("historical parse", case["sql"], record))
            entries.append(None)
            continue
        entry, = record["statements"]
        entries.append(entry)
    if prior:
        require(entries.count(None) == 38 and [e and e["canonical"] for e in entries] ==
                [c["prior"].get("canonical") for c in inputs], "prior canonical forms changed")
    else:
        require(digest([e["canonical"] for e in entries]) == CANONICAL and
                digest([e["ast"] for e in entries]) == TREES, "unreviewed current forms or typed trees")
    states = Counter()
    for case, entry in zip(inputs, entries, strict=True):
        for text in [case["sql"]] + ([entry["canonical"]] if entry else []):
            for state in ["00000", "42P01"]:
                observe(db, case, text, state)
        if not entry:
            continue
        path.write_text(json.dumps(env))
        body = pair(args.binary, path, case, entry, baseline=prior)
        if prior:
            require(body["status"] == "unsupported" and code(body) == "environment_type", body)
        else:
            receipt(case, body)
        path.write_text(json.dumps(dict(env, rawModeVariables=[])))
        raw, = invoke(args.binary, path, case["sql"])["statements"]
        require(raw == entry, ("raw variables changed result", case["sql"]))
        path.write_text(json.dumps(EMPTY))
        empty, = invoke(args.binary, path, case["sql"])["statements"]
        refusal = pair(args.binary, path, case, empty, baseline=prior)
        if case["assignment"] == "wholeColumns" and case["flow"] == "returning" and case["wrapper"] != "returnQuery":
            require(refusal["status"] == "invalid" and code(refusal) == OLD, refusal)
        elif prior:
            require(refusal["status"] == "unsupported" and code(refusal) == "plpgsql_write_projection", refusal)
        else:
            require(refusal["status"] == "invalid" and code(refusal) == MISSING and
                    refusal["mutationRows"]["target"] == ["dst"] and "outputColumns" not in refusal, refusal)
        states[code(refusal)] += 1
    return entries, dict(states)


def controls(args, path, db, env, inputs, entries):
    path.write_text(json.dumps(env))
    for case, entry in zip(inputs, entries, strict=True):
        if case["wrapper"] == "returnQuery":
            for old, new in [("vx int,vy int", "vx int"), ("vx int,vy int", "vx bigint,vy int")]:
                changed = dict(case, sql=case["sql"].replace(old, new))
                observe(db, changed, changed["sql"], "42804")
                if not entry:
                    continue
                row, = invoke(args.binary, path, changed["sql"])["statements"]
                names = '"vx" INTEGER' if new == "vx int" else '"vx" BIGINT, "vy" INTEGER'
                require(row["canonical"] == entry["canonical"].replace('"vx" INTEGER, "vy" INTEGER', names),
                        ("unreviewed signature change", row["canonical"]))
                mismatch = pair(args.binary, path, changed, row)
                require(mismatch["status"] == "invalid" and code(mismatch) == MISMATCH and
                        mismatch["mutationRows"]["types"] == ["int32", "int32"] and
                        "outputColumns" not in mismatch, mismatch)
                observe(db, changed, row["canonical"], "42804")
        elif case["command"] == "update":
            observe(db, case, case["sql"], "P0003")
            if entry:
                observe(db, case, entry["canonical"], "P0003")
    case = next(x for x in inputs if x["wrapper"] == "doInto" and x["flow"] == "returning"
                and x["assignment"] == "groupRow" and x["command"] == "update")
    for snapshot in (dict(tables=env["tables"]), dict(env, tables=env["tables"][:1]),
                     dict(env, plpgsqlCompositeTypes=[]), dict(env, extraState={})):
        path.write_text(json.dumps(snapshot))
        entry, = invoke(args.binary, path, case["sql"])["statements"]
        body = pair(args.binary, path, case, entry)
        require(body["status"] == "unsupported" and "mutationRows" not in body, ("incomplete scope", body))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--local-bin", type=Path, required=True)
    parser.add_argument("--baseline", action="store_true")
    args = parser.parse_args()
    inputs = cases()
    with TemporaryDirectory() as root, local_cluster(args.local_bin) as db, db.transaction(force_rollback=True):
        path = Path(root) / "schema.json"
        for text in START:
            db.execute(text, prepare=True)
        env = inventory(db)
        entries, states = check(args, path, db, env, inputs)
        controls(args, path, db, env, inputs, entries)
    print("PostgreSQL 16.15 PL/pgSQL mutation bodies",
          "prior 38 untyped, 10 deferred" if args.baseline else "48 verified, 32 result mismatches",
          "16 STRICT cardinality controls, empty-catalog outcomes", states)


if __name__ == "__main__":
    main()
