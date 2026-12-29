#!/usr/bin/env python3
"""Verify PL/pgSQL record loops over RETURNING mutations with PostgreSQL 16.15."""
import argparse
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path
from tempfile import TemporaryDirectory

import psycopg

from check_assurance_cli import EXE, ROOT
from check_definition_prerequisites_cli import code, digest
from check_initial_database_transitions_cli import local_cluster
from check_plpgsql_mutation_rows_cli import EMPTY, MISSING, invoke, pair
from check_postgresql_grammar_cli import require

FROZEN = ROOT / "docs/corpus/typed-coverage-v0.37/2026-12-22-procedural-mutations/loops/results.json"
SETUP = [
    "CREATE ROLE probe_runner NOLOGIN",
    "CREATE SCHEMA typed_probe AUTHORIZATION probe_runner",
    "CREATE SCHEMA empty_probe AUTHORIZATION probe_runner",
    "SET LOCAL ROLE probe_runner",
    "SET LOCAL search_path = typed_probe, pg_catalog",
    "CREATE TYPE cell AS (x int)",
    "CREATE TABLE dst(id int PRIMARY KEY, c cell, a cell[])",
]
STORE = "SELECT id,(c).x,(a[1]).x,array_lower(a,1),array_upper(a,1) FROM typed_probe.dst"
CALL = "SELECT * FROM loop_probe()"
HEAD = ("CREATE FUNCTION loop_probe() RETURNS TABLE (vx int,vy int) LANGUAGE plpgsql AS $$ "
        "DECLARE r record; BEGIN FOR r IN ")
TAIL = " LOOP vx:=r.x; vy:=r.y; RETURN NEXT; END LOOP; END $$"
FIELD = "postgresql.42703"
NO_ROWS = "plpgsql_loop.no_result"


def cases():
    require(sha256(FROZEN.read_bytes()).hexdigest() ==
            "dfbe4abce870af89f9ef13defc80685fb1e15f4a7eec52bea3aa49c68b864f4a", "loop evidence changed")
    writes = [dict(c, rule="matrix", output=(2, 3)) for c in json.loads(FROZEN.read_text())["cases"]
              if c["wrapper"] in {"recordFor", "returnQuery"} and c["command"] != "select"]
    loops = [c for c in writes if c["wrapper"] == "recordFor"]
    require(len(writes) == 32 and len(loops) == 16, "missing probe inputs")
    controls = [dict(c, rule="absentField", output="42703", sql=c["sql"].replace("vx:=r.x", "vx:=r.absent"))
                for c in loops]
    example = next(c for c in loops if c["cte"] and c["target"] == "groupRow" and c["command"] == "update")
    for rule, output, changes in [
        ("reordered", (3, 2), [("u AS x,v AS y", "v AS x,u AS y")]),
        ("repeated", (3, 3), [("u AS x,v AS y", "v AS x,v AS y")]),
        ("subset", (3, 3), [("u AS x,v AS y", "v AS f"), ("r.x", "r.f"), ("r.y", "r.f")]),
        ("renamed", (2, 3), [("r record", "item record"), ("FOR r IN", "FOR item IN"),
                             ("vx:=r.x; vy:=r.y", "vy:=item.y; vx:=item.x")]),
        ("hiddenField", "42703", [("u AS x", "u AS z")]),
        ("duplicate", "42703", [("v AS y", "v AS x")]),
        ("coercion", ("2", 3), [("vx int", "vx text")]),
        ("incomplete", (2, None), [("vy:=r.y; ", "")]),
    ]:
        text = example["sql"]
        for old, new in changes:
            require(text.count(old) == 1, ("mutation control", rule, old))
            text = text.replace(old, new)
        controls.append(dict(example, rule=rule, output=output, sql=text))
    for text in ["UPDATE dst SET c.x=2,a[1].x=3",
                 "MERGE INTO dst t USING (VALUES (1)) s(id) ON t.id=s.id WHEN MATCHED THEN UPDATE SET c.x=2,a[1].x=3"]:
        controls.append(dict(wrapper="recordFor", rule="noResult", output="42P11", sql=HEAD + text + TAIL))
    return writes + controls


# Canonical SQL, public typed trees, matched-snapshot and empty-snapshot assurances.
# Null entries represent historical parse misses, including the generated controls.
PINS = {
    True: (
        "4d829e11ec6a30c6ec49d31f663b1fc2f11bf4313fd505691ab022aaa7fc0464",
        "e7c49b15f970d76de0b1435af5acbed3b2562a9e1e96da0435db8c47d2fe7a00",
        "a6a5f7c01d7ef0a1d977a191760293530a5f21eb847587f6755a9418cf78e9a1",
        "594cdd853734bb9748eab0994d4b3f58caae543f99c53ec377f2401512f57d2c",
    ),
    False: (
        "01ad4aa445055a24efcd8e45ddb32b197b8ee1e7910f0870f373620a50109deb",
        "d26f8dc058bbefb7b8fcc9686bf216a0b7d6ea971b4a169002e8ba24f45061fa",
        "1b2a8bae70e9e34fb750185bc0f81c6c08ccdc7432f00b5f89046ae9212ca8cc",
        "76f83f978b80e3e643a2c860f927832fc8b28746fcc7154dc809df37c935ce96",
    ),
}


def inventory(db, table="dst", composite="cell"):
    def descriptor(name):
        cols = db.execute("""
            SELECT attname,format_type(atttypid,atttypmod),NOT attnotnull
            FROM pg_attribute WHERE attrelid=%s::regclass AND attnum>0 AND NOT attisdropped ORDER BY attnum
        """, (name,)).fetchall()
        return dict(schema="typed_probe", name=name, exposeUnqualified=True,
                    columns=[dict(name=n, type=t, nullable=b) for n, t, b in cols])
    target, cell = map(descriptor, [table, composite])
    require(db.execute("""SELECT current_user,current_schema,indkey::text
        FROM pg_index WHERE indrelid=%s::regclass AND indisprimary AND indimmediate
          AND indisvalid AND indpred IS NULL""", (table,)).fetchall() == [("probe_runner", "typed_probe", "1")],
        "unexpected effective schema, user or key")
    target["primaryKey"] = [target["columns"][0]["name"]]
    expected = ["integer", "cell", "cell[]", "integer"] if table == "dst" else ["integer", "item", "integer[]"]
    require([c["type"] for t in [target, cell] for c in t["columns"]] == expected, "wrong descriptors")
    return dict(tables=[target], plpgsqlCompositeTypes=[cell])


def observe(db, text, case, mode):
    created = False
    expected = {"regular": case["output"], "missing": "42P01", "zero": None}[mode]
    try:
        with db.transaction(force_rollback=True):
            if mode == "regular":
                db.execute("INSERT INTO dst(id) VALUES (1)")
            if mode == "missing":
                db.execute("SET LOCAL search_path = empty_probe, pg_catalog")
            db.execute(text, prepare=True)
            created = True
            result = db.execute(CALL, prepare=True).fetchall()
            after = db.execute(STORE).fetchall()
            require((result, after) == (([], []) if mode == "zero" else ([expected], [(1, 2, 3, 1, 1)])),
                    ("execution", text, mode, expected, result, after))
    except psycopg.Error as exc:
        require(created and exc.sqlstate == expected, ("creation or invocation", text, mode, expected, exc))
    require(db.execute(STORE).fetchall() == [] and
            db.execute("SELECT to_regprocedure('loop_probe()') IS NULL").fetchone() == (True,), "escaped rollback")


def read(args, path, inputs, env, empty):
    from check_plpgsql_creation_actions_cli import check_registration, previous
    path.write_text(json.dumps(env))
    replies = [invoke(args.binary, path, case["sql"]) for case in inputs]
    entries = [reply["statements"][0] if reply["status"] == "typed" else None for reply in replies]
    pins = PINS[args.baseline]
    for key, required in [("canonical", pins[0]), ("ast", pins[1]), ("static", pins[2 + empty])]:
        values = [entry and entry[key] for entry in entries]
        if key == "static" and empty and not args.baseline:
            # Verify every new installation against a supplied registry.
            # The historical digest still checks the entire body assurance.
            for i, (case, creation) in enumerate(zip(inputs, values, strict=True)):
                check_registration(args.binary, env, case["sql"], creation)
                if creation["status"] == "valid":
                    values[i] = previous(creation)
        actual = digest(values)
        require(actual == required, ("unreviewed loop data", key, empty, actual, required))
    if args.baseline:
        require(entries.count(None) == 34 and digest([r.get("diagnostic") for r in replies]) ==
                "1f2b58b083ca565e0231d415ff01bdd81565e416347c037affe0205d6f2457ae", "old parse misses")
    else:
        require(all(entries), "untyped mutation loop")
    return entries


def verified(case, body):
    rule = case["rule"]
    if rule in {"duplicate", "coercion", "incomplete"}:
        require(body["status"] == "unsupported" and code(body) == "environment_type"
                and "loopRows" not in body, body)
        return
    if rule == "noResult":
        require(body["status"] == "invalid" and code(body) == NO_ROWS
                and body["loopRows"] == dict(record="r", producesRows=False), body)
        return
    cte = case["cte"]
    common = dict(target=["dst"], command=case["command"], cte="changed" if cte else None,
                  aliases=["u", "v"] if cte else None, returned=["x", "y"], leafWrites=2)
    if case["wrapper"] == "returnQuery":
        require(body["mutationRows"] == dict(common, projected=["x", "y"], types=["int32", "int32"],
                locals=["vx", "vy"], destination=dict(kind="returnQuery")), body)
    else:
        projected = {"reordered": [["v", "x"], ["u", "y"]], "repeated": [["v", "x"], ["v", "y"]],
                     "subset": [["v", "f"]], "hiddenField": [["u", "z"], ["v", "y"]]}.get(
                         rule, [["u", "x"], ["v", "y"]] if cte else None)
        transfers = {"renamed": [("vy", "y"), ("vx", "x")], "subset": [("vx", "f"), ("vy", "f")],
                     "absentField": [("vx", "absent"), ("vy", "y")]}.get(rule, [("vx", "x"), ("vy", "y")])
        receipt = dict(common, record="item" if rule == "renamed" else "r", projection=projected,
                       recordFields=[y for x, y in projected] if projected else common["returned"],
                       assignments=[dict(output=name, field=field) for name, field in transfers])
        if rule in {"absentField", "hiddenField"}:
            require(body["status"] == "invalid" and code(body) == FIELD and "outputColumns" not in body
                    and body["loopRows"] == dict(receipt, missingField=transfers[0][1]), body)
            return
        require(body["loopRows"] == receipt, body)
    require(body["status"] == "valid" and body["evidence"] == "declarative-derivation"
            and body["externalConditions"] and body["outputColumns"] == body["outputCollations"] == []
            and body["routineOutputColumns"] == [dict(name=n, type="int32", nullable=True) for n in ("vx", "vy")]
            and "catalogUnchanged" not in body and "outputCatalog" not in body, body)


def nested_labels(args, path, db):
    db.execute("CREATE TYPE item AS (n int[])")
    db.execute("CREATE TABLE d(id int PRIMARY KEY, v item)")
    db.execute("INSERT INTO d VALUES(1)")
    path.write_text(json.dumps(inventory(db, "d", "item")))
    tests = []
    for alias, field in [("", "n"), ("", "v"), (" AS v", "v")]:
        change = "UPDATE d SET v.n[1]=4 RETURNING (v).n[1]" + alias
        text = HEAD + change + TAIL.replace("r.x", "r." + field).replace("r.y", "r." + field)
        tests.append((change, "v" if alias else "n", field, text, invoke(args.binary, path, text)))
    expected = ("ee12e7541ad28b7f6fc47b321fc1dc84aff6d370d86aec483cd70d3900a42af6" if args.baseline else
                "ba3badaaadbf292272c187880c98d2462753d772a50ac284bfbf8e8a08e3e6d7")
    require(digest([test[-1] for test in tests]) == expected, "unreviewed nested subscript forms")
    for change, label, field, text, record in tests:
        with db.transaction(force_rollback=True):
            descriptor, = db.execute(change, prepare=True).description
            require(descriptor.name == label, ("inferred field", descriptor, change))
        spellings = [text]
        if args.baseline:
            require(record["status"] == "typed-unavailable", record)
        else:
            entry, = record["statements"]
            body = pair(args.binary, path, dict(wrapper="recordFor", sql=text), entry)
            require(body["loopRows"]["returned"] == body["loopRows"]["recordFields"] == [label], body)
            if label == field:
                require(body["status"] == "valid", body)
            else:
                require(body["status"] == "invalid" and code(body) == FIELD
                        and body["loopRows"]["missingField"] == field, body)
            spellings.append(entry["canonical"])
        for sql in spellings:
            created = False
            try:
                with db.transaction(force_rollback=True):
                    db.execute(sql, prepare=True)
                    created = True
                    values = db.execute(CALL, prepare=True).fetchall()
                    require(field == label and values == [(4, 4)] and
                            db.execute("SELECT (v).n FROM d").fetchall() == [([4],)], (sql, values))
            except psycopg.Error as exc:
                require(created and field != label and exc.sqlstate == "42703", (sql, exc))
            require(db.execute("SELECT v IS NULL AND to_regprocedure('loop_probe()') IS NULL FROM d").fetchall()
                    == [(True,)], "nested label probe escaped rollback")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--local-bin", type=Path, required=True)
    parser.add_argument("--baseline", action="store_true")
    args = parser.parse_args()
    inputs = cases()
    require(len(inputs) == 58 and digest([case["sql"] for case in inputs]) ==
            "75db377bd65aab47f9312cf3e4a0f900225860b9746b50e2a9bfe43ba19567c0", "unreviewed loop function")
    regular, missing = Counter(), Counter()
    with TemporaryDirectory() as root, local_cluster(args.local_bin) as db, db.transaction(force_rollback=True):
        path = Path(root) / "schema.json"
        for text in SETUP:
            db.execute(text, prepare=True)
        env = inventory(db)
        entries = read(args, path, inputs, env, False)
        absent = read(args, path, inputs, EMPTY, True)
        for case, entry, empty in zip(inputs, entries, absent, strict=True):
            matrix = case["rule"] == "matrix"
            for text in [case["sql"]] + ([entry["canonical"]] if entry else []):
                observe(db, text, case, "regular")
                if matrix:
                    observe(db, text, case, "missing")
                if case["rule"] == "absentField" and case["command"] == "update":
                    observe(db, text, case, "zero")
            if not entry:
                if matrix:
                    regular["untyped"] += 1
                    missing["untyped"] += 1
                continue
            path.write_text(json.dumps(env))
            body = pair(args.binary, path, case, entry, baseline=args.baseline)
            if not args.baseline:
                verified(case, body)
            path.write_text(json.dumps(dict(env, rawModeVariables=[])))
            raw, = invoke(args.binary, path, case["sql"])["statements"]
            require(raw == entry, ("raw variables changed result", case["sql"]))
            path.write_text(json.dumps(EMPTY))
            refusal = pair(args.binary, path, case, empty, baseline=args.baseline)
            if matrix:
                regular[body["status"]] += 1
                missing[code(refusal)] += 1
                if not args.baseline:
                    require(refusal["status"] == "invalid" and "outputColumns" not in refusal, refusal)
        if args.baseline:
            require(regular == dict(untyped=12, valid=8, unsupported=12) and
                    missing == dict(untyped=12, plpgsql_mutation_rows=8, relation_binding=2,
                                    plpgsql_query_binding=2, **{MISSING: 8}), (regular, missing))
        else:
            require(regular == dict(valid=32) and missing == {MISSING: 30, "relation_binding": 2}, (regular, missing))
            update = next(case for case in inputs if case["rule"] == "reordered")
            upsert = next(c for c in inputs if c["rule"] == "matrix" and c["command"] == "upsert"
                          and c["wrapper"] == "recordFor" and c["cte"] and c["target"] == "groupRow")
            no_key = env["tables"][0].copy()
            del no_key["primaryKey"]
            for sample, scope in [(update, dict(tables=env["tables"])), (update, dict(env, plpgsqlCompositeTypes=[])),
                                  (update, dict(env, extraState={})), (upsert, dict(env, tables=[no_key]))]:
                path.write_text(json.dumps(scope))
                entry, = invoke(args.binary, path, sample["sql"])["statements"]
                body = pair(args.binary, path, sample, entry)
                require(body["status"] == "unsupported" and "loopRows" not in body, ("partial inventory", body))
        nested_labels(args, path, db)
    print("PostgreSQL 16.15 mutation loops and RETURN QUERY", "baseline" if args.baseline else "current",
          "matched", dict(regular), "missing", dict(missing), "26 controls, 8 zero-row checks, 3 nested subscript labels")


if __name__ == "__main__":
    main()
