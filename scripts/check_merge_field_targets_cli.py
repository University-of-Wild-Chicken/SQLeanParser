#!/usr/bin/env python3
"""MERGE INSERT field and array paths on a private PostgreSQL 16.15 cluster."""
import argparse
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory

import psycopg

from check_assurance_cli import EXE
from check_definition_prerequisites_cli import code, direct
from check_domain_production_pairs_cli import digest, typed
from check_initial_database_transitions_cli import local_cluster
from check_postgresql_grammar_cli import COMMIT, ROOT, require, strict_json
from check_postgresql_production_pairs_cli import probes
from check_vendored_postgresql_cli import collect

FROZEN = ROOT / "docs/corpus/typed-coverage-v0.37/2026-12-22-anchored-declarations/merge-fields/results.json"
EXPECTED = "73525c4af85a9140fa4fff1508f64cba9145d5557917932ab3ada8a71587290e"
SHAPE = "sqlean-pg16-composite-insert-v0.1"
EMPTY = {"tables": []}
MERGE = "MERGE INTO demo USING src ON false WHEN NOT MATCHED THEN INSERT "
INSERT = "INSERT INTO demo "

# Every direct MERGE input, including the twelve raw grammar/action failures.
PINS = (
    ("ce2f2c2c14f80518c5aee68f55ac9eb221288c7a002bc3e8ec41b246fd0a0b30",
     "b1cb5d0972b801e04be812fdc4ca8306183ff74a4a6906447862e2d22b6f8644",
     {5180, 5197, 5264, 5281}),
    ("320403539651f2b20effb2366ab7a74149704ddbfbc28dab4e9ee76385e912cb",
     "28929c2e9f241f8d8034d2c358748c82104dcb89a1c50758778918ca49ff664e",
     {73, 91, 96, 102, 103, 104, 108, 111}),
)


def invoke(binary, sql, *flags):
    proc = subprocess.run([binary, *flags], input=sql, text=True, capture_output=True, timeout=40)
    require(not proc.stderr, (sql, proc.stderr))
    return proc.returncode, strict_json(proc.stdout)


def preserved(binary, path):
    prefix = re.compile(r"^\s*merge\s+into", re.I)
    generated = [(i, x["sql"]) for i, x in enumerate(probes() + probes(True))
                 if x["mode"] == "default" and prefix.match(x["sql"])]
    commit, _, sources, _ = collect()
    upstream = list(enumerate(sorted(q for q in sources if prefix.match(q))))
    require(commit == COMMIT and len(generated) == 169 and len(upstream) == 143, "MERGE inventories")
    for rows, (inputs, expected, errors) in zip([generated, upstream], PINS, strict=True):
        require(digest(rows) == inputs, "changed MERGE input spellings")
        for i, sql in rows:
            if i in errors:
                rc, raw = invoke(binary, sql, "--postgres-typed")
                if rows is generated:
                    expected_code = "42601" if i in (5180, 5264) else "0A000"
                    require(rc == 1 and raw["status"] == "grammar-rejected" and raw["evidence"] == "postgresql-raw-action" and
                            code(raw) == "postgresql." + expected_code, (i, raw))
                else:
                    require(rc == 1 and raw["status"] == "grammar-rejected", (i, raw))
        texts = [sql for i, sql in rows if i not in errors]
        for env in (EMPTY, None):
            original = typed(binary, path, texts, env)
            rendered = typed(binary, path, [row["canonical"] for row in original], env)
            for records in (original, rendered):
                require(digest([(r["ast"], r["canonical"], r["static"]) for r in records]) == expected,
                        "changed MERGE AST, rendering or static decision")


def relation(name, columns):
    return dict(schema="public", name=name, exposeUnqualified=True,
                columns=[dict(name=n, type=t, nullable=True) for n, t in columns])


def catalog(extended):
    cols = [("arr", "int[]"), ("c", "public.cell"), ("a", "cell[]")]
    fields = [("x", "int")]
    tables = [relation("src", [("n", "int")])]
    if extended:
        tables.append(relation("crate", [("item", "cell")]))
        cols += [("id", "int"), ("t.v", "cell"), ("b", "crate")]
        fields += [("nums", "int[]"), ("Δ", "int")]
    tables.append(relation("demo", cols))
    return dict(tables=tables, plpgsqlCompositeTypes=[relation("cell", fields)])


SETUP = [
    'CREATE TYPE cell AS (x int, nums int[], "Δ" int)',
    "CREATE TABLE crate(item cell)",
    'CREATE TABLE demo(arr int[], c cell, a cell[], id int, "t.v" cell, b crate)',
    "CREATE TABLE src(n int)",
    "INSERT INTO src VALUES (3)",
]
# Suffix, SQLSTATE, projection, stored value. These are the same paths in
# direct INSERT and in the not-matched arm, with native rollback after each.
PAIRS = [
    ("(c.x) VALUES (3)", "00000", "(c).x", 3),
    ("(a[1].x) VALUES (3)", "00000", "(a[1]).x", 3),
    ("(a[1][2].x) VALUES (4)", "00000", "(a[1][2]).x", 4),
    ("(b.item.x) VALUES (7)", "00000", "(b).item.x", 7),
    ("(a[1].nums[2]) VALUES (5)", "00000", "(a[1]).nums[2]", 5),
    ("(c.x,a[2].nums[3],id) VALUES (1,2,3)", "00000", "(c).x + (a[2]).nums[3] + id", 6),
    ("(c.x,c.x) VALUES (1,2)", "00000", "(c).x", 2),
    ("(c.x,c.nums[1:2]) VALUES (4,ARRAY[5,6])", "00000", "(c).x + (c).nums[2]", 10),
    ('("t.v"."Δ") OVERRIDING SYSTEM VALUE VALUES (9)', "00000", '("t.v")."Δ"', 9),
    ("(c.z) VALUES (3)", "42703", None, None),
    ("(missing.x) VALUES (3)", "42703", None, None),
    ("(id.x) VALUES (3)", "42804", None, None),
    ("(arr[1].x) VALUES (3)", "42804", None, None),
    ("(a[1:2].x) VALUES (3)", "42804", None, None),
    ("(c[1].x) VALUES (3)", "42804", None, None),
    ("(c.x,c) VALUES (3,NULL)", "42701", None, None),
    ("(c.x,id) VALUES (3)", "42601", None, None),
    ("(c.x) VALUES (DEFAULT)", "0A000", None, None),
    ("(a[1].x) VALUES (DEFAULT)", "0A000", None, None),
    ("(c.x) VALUES ('bad')", "22P02", None, None),
    ("(c.x) VALUES ('4'::text)", "42804", None, None),
]
EXTRA = [
    (MERGE + "(c.*) VALUES (3)", "0A000", None, None),
    (MERGE + "(a[src.n].x) VALUES (src.n+2)", "00000", "(a[3]).x", 5),
    (MERGE + "(c.x) VALUES (demo.id)", "42P01", None, None),
    (MERGE + "(a[demo.id].x) VALUES (3)", "42P01", None, None),
    ("MERGE INTO public.demo d USING src s ON d.id=s.n WHEN NOT MATCHED AND s.n > 2 "
     "THEN INSERT (c.x,id) OVERRIDING USER VALUE VALUES (s.n,1)", "00000", "(c).x + id", 4),
    ("MERGE INTO demo USING (VALUES (3)) AS s(n) ON false WHEN NOT MATCHED THEN "
     "INSERT (c.nums[s.n]) VALUES (s.n)", "00000", "(c).nums[3]", 3),
]
EXTENDED = [(prefix + sql, state, expr, value) for sql, state, expr, value in PAIRS
            for prefix in [INSERT, MERGE]] + EXTRA


def native(db, text, state, expr, expected):
    require(text.startswith(("MERGE INTO ", "INSERT INTO ")) and ";" not in text.removesuffix(";"), text)
    try:
        with db.transaction(force_rollback=True):
            count = db.execute(text, prepare=True).rowcount
            require(state == "00000" and count == 1, (text, state, count))
            require(db.execute("SELECT " + expr + " FROM demo").fetchall() == [(expected,)], (text, expr))
    except psycopg.Error as e:
        require(e.sqlstate == state, (text, state, e.sqlstate))


def item(binary, sql, path=None, gap=False):
    rc, result = invoke(binary, sql, "--postgres-typed", *(["--schema", path] if path else []))
    if gap:
        require(rc == 3 and result["status"] == "typed-unavailable", (sql, result))
        return None
    require(rc == 0 and result["status"] == "typed", (sql, result))
    row, = result["statements"]
    return row


def check_pair(binary, sql, path=None, gap=False):
    row = item(binary, sql, path, gap)
    if not gap:
        other = item(binary, row["canonical"], path)
        for key in ("canonical", "ast", "static"):
            require(row[key] == other[key], (key, sql))
    return row


def targets(row):
    ast = row["ast"]
    if "merge" in ast:
        clause, = ast["merge"]["statement"]["clauses"]
        return clause["action"]["insertFields"]["targets"]
    return ast["mutationTree"]["program"]["insert"]["command"]["columns"]


def valid_fields(row):
    doc = row["static"]
    require(doc["profile"] == SHAPE and doc["status"] == "valid" and
            doc["evidence"] == "declarative-derivation" and doc["externalConditions"] and
            doc["catalogUnchanged"] and doc["outputColumns"] == doc["outputCollations"] == [] and
            [c["name"] for c in doc["assignmentColumns"]] == [t["name"] for t in targets(row)], row)


def probe(args, path, db):
    # The original measured counterexamples are immutable inputs. Compare
    # the two previously unavailable arms with their direct INSERT targets.
    require(sha256(FROZEN.read_bytes()).hexdigest() == EXPECTED, "changed probe")
    record = strict_json(FROZEN.read_text(encoding="utf-8"))
    require(record["postgresqlCommit"] == COMMIT and len(record["cases"]) == 12, "wrong probe")
    path.write_text(json.dumps(catalog(False)))
    for cmd in record["nativeSetup"]:
        db.execute(cmd, prepare=True)
    controls, paired_targets = [], {}
    for i, case in enumerate(record["cases"]):
        sql = case["sql"]
        rc, raw = invoke(args.binary, sql, "--postgres-grammar")
        require(rc == 0 and raw["status"] == "grammar-accepted" and raw["postgresqlCommit"] == COMMIT and
                raw["sql"] == sql and raw["statementFamilies"] == [case["family"]], raw)
        native(db, sql, "00000", case["projection"], 3)
        gap = args.baseline and i in (9, 11)
        fresh = check_pair(args.binary, sql, gap=gap)
        supplied = check_pair(args.binary, sql, path, gap)
        if gap:
            continue
        canonical = fresh["canonical"]
        require(canonical == supplied["canonical"] and fresh["ast"] == supplied["ast"], sql)
        if i in (9, 11):
            target = '"c"."x"' if i == 9 else '"a"[1]."x"'
            expected = f'MERGE INTO "demo" USING "src" ON FALSE WHEN NOT MATCHED THEN INSERT ({target}) VALUES (3);'
        else:
            expected = case["first"]["canonical"]
            controls.append((i, fresh["ast"], fresh["static"], canonical))
        require(canonical == expected, (sql, canonical))
        native(db, canonical, "00000", case["projection"], 3)
        report = supplied["static"]
        if i < 8 or args.baseline:
            require(report["status"] == "unsupported" and code(report) ==
                    ("environment_type" if i < 8 else "mutation_target.coverage"), (i, report))
        else:
            valid_fields(supplied)
            require(report["assignmentColumns"][0]["type"] == "int32", supplied)
            if i % 2 == 0:
                paired_targets[case["target"]] = targets(supplied)
            else:
                require(paired_targets[case["target"]] == targets(supplied), (sql, supplied))
    require(len(controls) == 10 and digest(controls) ==
            "7a6cf2f21a696d18d08cd4ab63109f1dc378861dc7af51fe01305cf562e951c6", "changed probe controls")


def extended(args, path, db):
    path.write_text(json.dumps(catalog(True)))
    for cmd in SETUP:
        db.execute(cmd, prepare=True)
    forms, rows, reports, results = [], [], [], []
    for i, (sql, state, expr, value) in enumerate(EXTENDED):
        gap = args.baseline and sql.startswith("MERGE ")
        row = check_pair(args.binary, sql, path, gap)
        if gap:
            results.append((i, "typed-unavailable"))
            continue
        report = row["static"]
        results.append((i, row["ast"], row["canonical"], report))
        forms.append((sql, row["canonical"]))
        rows.append((i, sql, row["canonical"]))
        reports.append(report)
        if args.baseline:
            require(report["status"] == ("invalid" if "missing.x" in sql else "unsupported"), (i, report))
        else:
            if state == "00000":
                valid_fields(row)
            else:
                expected = "relation_reference" if state == "42P01" else "postgresql." + state
                require(report["profile"] == SHAPE and report["status"] == "invalid" and
                        code(report) == expected and "assignmentColumns" not in report, (i, report))
            if i < 2 * len(PAIRS):
                if i % 2:
                    require(targets(row) == previous, (i, row))
                else:
                    previous = targets(row)
    forms_pin = ("2de554b21e4184778c43d5ea493486731834c16c0ff49e29aed3143bebd0a07a" if args.baseline else
                 "a61ca19e091dd1218672b0316ac301ea61f65ff966d135d6d5b845b8435add98")
    reports_pin = ("ccbdf075126eebf931592251368094efb4499af46ead4abd5744202ca077bc2d" if args.baseline else
                   "aa0ad6517fe07f67d09921864ad02c8a312bff0ae3871e09f6f9d2d53a6008a1")
    require(digest([q for q, *_ in EXTENDED]) == "d5dc4dfbfeba89234a32ed306ca2e1cfdbd354006ece881c6c72b8b4bc5ca7aa"
            and digest(forms) == forms_pin and digest(results) == reports_pin, "unreviewed field assignment")
    if not args.baseline:
        direct(args.binary, path, rows, reports)
    rendered = dict(forms)
    for sql, state, expr, value in EXTENDED:
        native(db, sql, state, expr, value)
        if sql in rendered:
            native(db, rendered[sql], state, expr, value)
    if not args.baseline:
        partial = catalog(True)
        del partial["plpgsqlCompositeTypes"]
        path.write_text(json.dumps(partial))
        for sql, *_ in EXTENDED[:4]:
            report = check_pair(args.binary, sql, path)["static"]
            require(report["status"] == "unsupported" and code(report) == "merge_field_descriptor" and
                    "assignmentColumns" not in report, report)
    print("Extended assignments", dict(Counter(r["status"] for r in reports)), "typed gaps", 48 - len(reports))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--local-bin", type=Path, required=True)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--baseline", action="store_true")
    args = parser.parse_args()
    with TemporaryDirectory() as tmp:
        path = Path(tmp) / "schema.json"
        preserved(args.binary, path)
        with local_cluster(args.local_bin) as db:
            with db.transaction(force_rollback=True):
                probe(args, path, db)
            with db.transaction(force_rollback=True):
                extended(args, path, db)
    print("PostgreSQL 16.15 MERGE INSERT", "prior" if args.baseline else "current",
          "12 frozen probes, 48 additional comparisons, 169 generated and 143 source inputs preserved.")


if __name__ == "__main__":
    main()
