#!/usr/bin/env python3
"""COPY TO over written mutations, against an isolated PostgreSQL 16.15."""
import argparse
from collections import Counter
from copy import deepcopy
from hashlib import sha256
import json
from pathlib import Path
import re
from tempfile import TemporaryDirectory

import psycopg

from check_assurance_cli import EXE
from check_copy_cli import CATALOG, PROFILE
from check_definition_prerequisites_cli import code, direct
from check_domain_production_pairs_cli import digest, typed
from check_initial_database_transitions_cli import local_cluster
from check_merge_field_targets_cli import check_pair, invoke
from check_postgresql_grammar_cli import COMMIT, ROOT, require
from check_postgresql_production_pairs_cli import probes
from check_vendored_postgresql_cli import collect

FROZEN = ROOT / "docs/corpus/typed-coverage-v0.37/2026-12-22-field-targets/grouped/results.json"
FROZEN_SHA = "b915f19d26f04465d30d6256db1ceb8902e7fb24cfed3df827b78353abec0efe"
EMPTY = {"tables": []}

# All direct COPY spellings. Rejected cases include psql variables.
# The three hashes cover the input, explicit empty tables and default context.
PINS = [
    ("b49adf2180579d2863df38146831dbbbce8dfa7f5fa462a80810d235a0d5f43e",
     "736c708627e715ee518b3a25465adda4001db639798d23866f52e39e8eec401f",
     "547a30a315da4f8f869b8370ff83bdd41af876a0252a25b90f1d581fe0b11c54",
     {1189, 1192, 1203}),
    ("c47b9d67a63e0c1a0f464b90adea93f426a60d62f5e59acd89cf8cb76979b710",
     "a878c051b473d76f60f7eaae43f1bc493df6541fe9da1c0ebc3e44cb2a982c1e",
     "5cf2e75fda1ca5a3f1a38d2507462e6b6066535b33cd4b2df8db4270d63e25be",
     {16, 19, 20, 21, 24, 25, 26, 38, 39, 40, 41, 46, 63, 64, 65, 66, 75, 76, 77, 79, 80,
      84, 85, 86, 87, 95, 96, 97, 98, 125, 127, 146, 192, 194, 195, 228, 229, 230, 231, 253, 254, 262}),
]


def preserved(binary, path):
    prefix = re.compile(r"^\s*copy\b", re.I)
    generated = [(i, x["sql"]) for i, x in enumerate(probes() + probes(True))
                 if x["mode"] == "default" and prefix.match(x["sql"])]
    commit, _, sources, _ = collect()
    upstream = list(enumerate(sorted(q for q in sources if prefix.match(q))))
    require(commit == COMMIT and len(generated) == 69 and len(upstream) == 267, "COPY inventories")
    for rows, (inputs, supplied, default, rejected) in zip((generated, upstream), PINS, strict=True):
        require(digest(rows) == inputs, "changed COPY input inventory")
        for i, sql in rows:
            if i in rejected:
                rc, raw = invoke(binary, sql, "--postgres-typed")
                require(rc == 1 and raw["status"] == "grammar-rejected", (i, raw))
                if rows is generated:
                    require(code(raw) == "postgresql.42601", (i, raw))
        texts = [sql for i, sql in rows if i not in rejected]
        for env, expected in [(EMPTY, supplied), (None, default)]:
            original = typed(binary, path, texts, env)
            rendered = typed(binary, path, [r["canonical"] for r in original], env)
            for records in (original, rendered):
                require(digest([(r["ast"], r["canonical"], r["static"]) for r in records]) == expected,
                        ("changed COPY AST, rendering or static decision", len(rows), env))
    print("Preserved all 69 generated and 267 vendored COPY spellings including 45 raw rejections")


# SQL, PostgreSQL protocol output or SQLSTATE, expected result column names
# or checker diagnostic. A named non-SQLSTATE diagnostic can also preserve
# an unsupported boundary even when the native query succeeds.
def case(body, native, expected, options=""):
    return (f"COPY ({body}) TO STDOUT{options}", native, expected)


FIELDS = [
    case('UPDATE public.dst AS d SET (a[1].x,c.x) = (SELECT 4,3) RETURNING (a[1]).x AS "α",(c).x AS "β"',
         "α,β\n4,3\n".encode(), ["α", "β"], " (FORMAT csv, HEADER)"),
    case("UPDATE dst SET c.x=2,a[2].x=3 RETURNING (c).x AS c1, (a[2]).x AS a1", b"2\t3\n", ["c1", "a1"]),
    case("UPDATE dst SET (c.nope,a[1].x)=ROW(1,2) RETURNING (c).x", "42703", "postgresql.42703"),
    case("UPDATE dst SET c.x=42 RETURNING (c).nope", "42703", "postgresql.42703"),
    case("UPDATE dst SET c.x=42", "0A000", "postgresql.0A000"),
    case("UPDATE dst SET c.x=TRUE RETURNING (c).x", "42804", "assignment_cast"),
    case("UPDATE dst SET (c.x,a[1].x)=ROW(2) RETURNING (c).x", "42601", "postgresql.42601"),
    case("UPDATE dst SET c.x=id RETURNING (c).x", b"1\n", "copy.field_scope"),
    case("UPDATE dst SET c.x=3 WHERE id=1 RETURNING (c).x", b"3\n", "copy.field_scope"),
    case("UPDATE dst SET c.x=3 RETURNING (c).x", "42703", "postgresql.42703",
         " (FORMAT csv, FORCE_QUOTE (absent))"),
    case("UPDATE dst SET c.x=3 RETURNING (c).x", b'"3"\n', ["x"], " (FORMAT csv, FORCE_QUOTE (x))"),
    case("UPDATE dst SET c.x=3 RETURNING (c).x", "42601", "postgresql.42601", " (FORMAT csv,FORMAT csv)"),
    case("INSERT INTO dst(id) VALUES(1) ON CONFLICT(id) DO UPDATE SET (c.x,a[1].x)=ROW(4,5) "
         "RETURNING id,(c).x,(a[1]).x", b"1\t4\t5\n", ["id", "x", "x"]),
    case("INSERT INTO dst(id) VALUES(1) ON CONFLICT(id) DO UPDATE SET c.x=EXCLUDED.id RETURNING (c).x",
         b"1\n", "copy.field_scope"),
    case("UPDATE dst SET (c.x,a[1].x)=(SELECT 4,5) RETURNING (c).x", b"4\n", ["x"]),
    case("WITH src(k) AS (VALUES(1)) INSERT INTO dst(id) SELECT k FROM src WHERE true ON CONFLICT(id) "
         "DO UPDATE SET c=ROW(2), a=ARRAY[ROW(3)::public.cell, ROW(4)::cell] RETURNING (c).x,(a[2]).x",
         b"2\t4\n", ["x", "x"]),
    case("INSERT INTO dst(id,c.x,a[1].x) VALUES(2,3,4) RETURNING (c).x AS lhs,(a[1]).x AS rhs",
         b"3\t4\n", ["lhs", "rhs"]),
]

ORDINARY = [
    case("UPDATE n SET (i,j)=ROW(2,3) RETURNING i,j", b"2\t3\n", ["i", "j"]),
    case("UPDATE n SET arr[1]=4 RETURNING arr[1]", b"4\n", ["arr"]),
    case("INSERT INTO n(arr[1]) VALUES (4) RETURNING arr[1]", b"4\n", ["arr"]),
    case("WITH t(i) AS (VALUES(3)) INSERT INTO n(i) SELECT i FROM t RETURNING i", b"3\n", ["i"]),
    case("WITH t(i) AS (VALUES(3)) DELETE FROM n RETURNING i", b"1\n", ["i"]),
    case("WITH t(i) AS (VALUES(3)) UPDATE n SET i=4", "0A000", "postgresql.0A000"),
    case("UPDATE n SET (i,j)=ROW(2) RETURNING i,j", "42601", "postgresql.42601"),
    case("UPDATE n SET arr[1]=TRUE RETURNING arr[1]", "42804", "assignment_cast"),
    case("UPDATE n SET (i,j)=(SELECT 2,3) RETURNING i,j", b"2\t3\n", ["i", "j"]),
    case("WITH t AS (DELETE FROM n RETURNING i) SELECT i FROM t", b"1\n", ["i"]),
    case("WITH dst(i) AS (VALUES(3)) UPDATE n SET (i,j)=ROW(5,6) RETURNING i,j", b"5\t6\n", ["i", "j"]),
    case("UPDATE n SET (i,z)=ROW(1,2) RETURNING i,j", "42703", "write_targets"),
    case("UPDATE n SET (i,j)=ROW(2,3) RETURNING i,j", b"i,j\n2,3\n", ["i", "j"], " (FORMAT csv, HEADER)"),
]


def snapshot(db, composite):
    result, = db.execute(CATALOG).fetchone()
    table, = result["tables"]
    if composite:
        primary, = db.execute("""
            SELECT array_agg(attname ORDER BY k.seq)
            FROM pg_index i CROSS JOIN LATERAL unnest(i.indkey) WITH ORDINALITY k(n,seq)
            JOIN pg_attribute a ON a.attnum=k.n
            WHERE i.indrelid='dst'::regclass AND i.indrelid=a.attrelid
            AND i.indisprimary AND i.indisvalid AND i.indimmediate""").fetchone()
        require(primary == ["id"], primary)
        table["primaryKey"] = primary
        fields, = db.execute("""
            SELECT json_agg(json_build_object('name',attname,'type',format_type(atttypid,atttypmod),
                            'nullable',NOT attnotnull) ORDER BY attnum)
            FROM pg_attribute WHERE attrelid='cell'::regclass AND attnum>0 AND NOT attisdropped""").fetchone()
        require(fields == [dict(name="x", type="integer", nullable=True)], fields)
        result["plpgsqlCompositeTypes"] = [
            dict(schema="public", name="cell", exposeUnqualified=True, columns=fields)]
    return result


def native(db, sql, expected):
    # The only channel exercised by this gate is the private client stream.
    require(";" not in sql.removesuffix(";") and
            re.fullmatch(r"COPY\s*\(.+\) TO STDOUT(?: WITH)?(?: \(.*\))?;?", sql, re.I | re.S), sql)
    try:
        with db.transaction(force_rollback=True):
            with db.cursor().copy(sql) as transfer:
                observed = b"".join(bytes(chunk) for chunk in transfer)
    except psycopg.Error as exc:
        observed = exc.sqlstate
    require(observed == expected, (sql, observed, expected))


def verify(report, expected):
    require(report["profile"] == PROFILE, report)
    if isinstance(expected, list):
        require(report["status"] == "valid" and report["evidence"] == "declarative-derivation"
                and report["catalogUnchanged"] and report["externalConditions"]
                and report["outputColumns"] == report["outputCollations"] == []
                and report["copyOptions"]["encoding"] == "UTF8"
                and report["copyColumns"] == [dict(name=n, type="int32", nullable=(n != "id"))
                                             for n in expected], report)
    else:
        invalid = expected.startswith("postgresql.") or expected in {
            "copy.impossible", "copy.missing_relation", "write_targets"}
        require(report["status"] == ("invalid" if invalid else "unsupported") and
                code(report) == expected and "copyColumns" not in report, report)


def checked(args, path, env, cases, missing=()):
    path.write_text(json.dumps(env))
    pairs, reports, rows = [], [], []
    for i, (sql, payload, expected) in enumerate(cases):
        rc, raw = invoke(args.binary, sql, "--postgres-grammar")
        require(rc == 0 and raw["status"] == "grammar-accepted" and raw["postgresqlCommit"] == COMMIT and
                raw["sql"] == sql and raw["statementFamilies"] == ["CopyStmt"], raw)
        gap = args.baseline and i in missing
        row = check_pair(args.binary, sql, path, gap)
        if gap:
            continue
        static = row["static"]
        verify(static, expected)
        pairs.append((i, sql, row["canonical"]))
        reports.append(static)
        rows.append((i, row))
    direct(args.binary, path, pairs, reports)
    return rows


def subjects(row):
    return row["ast"]["copyCommand"]["cmd"]["subject"]


def replay(db, cases, rows, expected_forms):
    # Review canonical SQL before sending any of it to the isolated server.
    require(digest([(i, row["canonical"]) for i, row in rows]) == expected_forms,
            "unreviewed COPY canonical form")
    for sql, payload, _ in cases:
        native(db, sql, payload)
    for i, row in rows:
        native(db, row["canonical"], cases[i][1])


def frozen(args, path, db):
    data = FROZEN.read_bytes()
    require(sha256(data).hexdigest() == FROZEN_SHA, "changed grouped assignment probe")
    probe = json.loads(data)
    copy = [c for c in probe["cases"] if c["wrapper"] == "copy"]
    others = [c for c in probe["cases"] if c["wrapper"] != "copy"]
    require(len(copy) == 12 and len(others) == 36 and probe["nativeCounts"] == {"00000": 48}, probe.keys())
    controls = typed(args.binary, path, [c["sql"] for c in others], None)
    other_replay = typed(args.binary, path, [r["canonical"] for r in controls], None)
    for case, row, other in zip(others, controls, other_replay, strict=True):
        require(row["canonical"] == other["canonical"] == case["first"]["canonical"]
                and row["ast"] == other["ast"], case["sql"])
    gaps = {i for i, c in enumerate(copy) if c["first"]["status"] == "typed-unavailable"}
    require(gaps == set(range(12)) - {0, 4}, gaps)
    absent = [(c["sql"], "42P01", "copy.missing_relation") for c in copy]
    setup = probe["nativeSetup"]
    db.execute(setup[0])
    rows = checked(args, path, EMPTY, absent, gaps)
    for i, row in rows:
        report = row["static"]
        require(report["refutation"] == "closed-copy-target" and
                report["staticContract"]["missingRelation"] == ["dst"], (i, report))
    expected_forms = ("dc9e392f1187950773a882aaf8af07653833439e2ae921a8f3837f7580b41f7e"
                      if args.baseline else "fbbcd5f0695879fb6177aa2c99b3f6d1223e9a76bfdc3eb8966a32028222dbe9")
    replay(db, absent, rows, expected_forms)
    for sql in setup[1:]:
        db.execute(sql)
    env = snapshot(db, True)
    cases = [(c["sql"], b"2\t3\n", "environment_type" if args.baseline else ["x", "x"]) for c in copy]
    rows = checked(args, path, env, cases, gaps)
    for i, row in rows:
        c = copy[i]
        if i not in gaps:
            require("statement" in subjects(row) and c["first"]["canonical"] == row["canonical"], c)
            continue
        tree = subjects(row)["mutation"]["tree"]
        if c["command"] == "withUpsert":
            require(len(tree["common"]["bindings"]) == 1, tree)
            tree = tree["common"]["body"]
        sets = (tree["update"] if c["command"] == "update"
                else tree["insert"]["command"]["conflict"][1]["update"])["assignments"]
        if c["assignment"].startswith("group"):
            group, = sets
            group = group["multiple"]
            require(group["source"]["constructor"] ==
                    ("row" if c["assignment"] == "groupRow" else "scalarQuery"), group)
            targets = group["targets"]
        else:
            targets = [s["single"]["target"] for s in sets]
        left, right = targets
        require((left["name"], right["name"]) == ("c", "a"), targets)
        if c["assignment"] == "wholeColumns":
            require(left["steps"] == right["steps"] == [], targets)
        else:
            require(left["steps"] == [{"field": {"name": "x"}}] and
                    [list(s) for s in right["steps"]] == [["subscripts"], ["field"]] and
                    right["steps"][1] == left["steps"][0], targets)
    replay(db, cases, rows, expected_forms)
    print(f"Grouped assignments {36 + len(rows)}/48 typed, {len(rows)}/12 COPY, "
          f"full catalog {dict(Counter(r['static']['status'] for _, r in rows))}")
    if not args.baseline:
        trial = cases[1][0]
        for key, expected in [("plpgsqlCompositeTypes", "merge_field_descriptor"), ("copyState", "copy.catalog")]:
            partial = deepcopy(env)
            del partial[key]
            checked(args, path, partial, [(trial, None, expected)])
        partial = deepcopy(env)
        partial["copyState"]["relations"][0]["updatable"] = ["id"]
        checked(args, path, partial, [(trial, None, "copy.query_privileges")])
        checked(args, path, EMPTY, [(FIELDS[i][0], None, "copy.impossible") for i in [4, 11]])
    return env


def controls(args, path, db, env, cases):
    rows = checked(args, path, env, cases, range(len(cases)))
    for _, row in rows:
        require("mutation" in subjects(row), row["ast"])
    if cases is FIELDS:
        inputs = "ad022e3b4ce7c83f5c1b73a2511a6db33ae2590dd80657025c6a9cb8fdf563f3"
        forms = "2ea3de4ca9c8e1a2ac2d68ab2c01f719ea33fa9dda5980275ccb87a49eaf58f3"
    else:
        inputs = "6bba497df948dc7b820b9056f7e7815f73f74120297b623908cd5a033d33aeb5"
        forms = "50100beb2254ecbc0b002b159077b2dc01e81d81832da29cd2ad850217ecf9c0"
    require(digest([sql for sql, _, _ in cases]) == inputs, "unreviewed COPY controls")
    replay(db, cases, rows, digest([]) if args.baseline else forms)
    print(len(cases), "additional COPY controls", len(rows), "typed",
          dict(Counter(r["static"]["status"] for _, r in rows)))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--baseline", action="store_true")
    parser.add_argument("--local-bin", type=Path, required=True)
    args = parser.parse_args()
    with TemporaryDirectory() as tmp:
        path = Path(tmp) / "catalog.json"
        preserved(args.binary, path)
        with local_cluster(args.local_bin.resolve()) as db:
            with db.transaction(force_rollback=True):
                env = frozen(args, path, db)
                controls(args, path, db, env, FIELDS)
            with db.transaction(force_rollback=True):
                db.execute("CREATE TABLE n(i int,j int,arr int[])")
                db.execute("INSERT INTO n VALUES(1,2,ARRAY[3])")
                controls(args, path, db, snapshot(db, False), ORDINARY)


if __name__ == "__main__":
    main()
