#!/usr/bin/env python3
"""Compare anchored row variables and cursor arguments with PostgreSQL 16.15."""
import argparse
from collections import Counter
from hashlib import sha256
from itertools import product
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from check_plpgsql_perform_sets_cli import EXE, check_pair, local_cluster, native, require, typed


PROBE = (Path(__file__).resolve().parents[1] / "docs/corpus/typed-coverage-v0.37"
         / "2026-12-22-perform-sets/declarations/results.json")


def compare(args, db, path, examples):
    counts = Counter()
    for case in examples:
        text = case["sql"]
        native(db, text)
        if case["control"]:
            item, _ = check_pair(args.binary, path, text, "valid")
            require(item["canonical"] == case["first"]["canonical"], case["id"])
            counts["controls"] += 1
        elif args.baseline:
            typed(args.binary, path, text, "in PL/pgSQL body:")
            counts["gaps"] += 1
            continue
        else:
            item, _ = check_pair(args.binary, path, text, "valid")
            tag = "rowSpecified" if case["group"] == "rowDeclaration" else "anchoredCursor"
            require(tag in item["ast"]["doBlock"]["body"]["locals"][-1], item)
            counts[tag] += 1
        native(db, item["canonical"])
    expected = {"gaps": 16} if args.baseline else {"rowSpecified": 8, "anchoredCursor": 8}
    require(counts == dict(expected, controls=4), counts)
    print("PL/pgSQL declaration replay", counts)


def block(head, body="NULL;"):
    return f"DO $$ DECLARE {head} BEGIN {body} END $$"


def matrix(binary, db, path):
    for const, table, required, op in product(
            ["", "CONSTANT "], ["probe_source", "public.probe_source"],
            ["", " NOT NULL"], [":=", "=", "DEFAULT"]):
        text = block(f'"R" {const}{table}%ROWTYPE{required} {op} ROW(42, \'abc\');',
                     'ASSERT "R".id = 42 AND "R".tag = \'abc\';')
        original, _ = check_pair(binary, path, text, "valid")
        node = original["ast"]["doBlock"]["body"]["locals"][0]["rowSpecified"]
        require(node["name"] == "R" and node["constant"] == bool(const) and
                node["notNull"] == bool(required) and node["table"] == "probe_source" and
                node["schema"] == ("public" if "." in table else None), node)
        for source in (text, original["canonical"]):
            native(db, source)
    print("Row declarations with quoted names, modifiers and initializer spellings", 24)


def boundaries(binary, db, path):
    cursor = "n int; c CURSOR(a n%TYPE) FOR VALUES (a);"
    required = "r probe_source%ROWTYPE NOT NULL := ROW(1, 'first');"
    examples = [
        (block(required, "r := NULL;"), "22004", "postgresql.22004"),
        (block(required, "DECLARE x ALIAS FOR r; BEGIN x := NULL; END;"), "22004", "postgresql.22004"),
        (block(required, "DECLARE r probe_source%ROWTYPE; BEGIN r := NULL; END;"), "00000", None),
        (block(required, "r.id := NULL; r := ROW(NULL,NULL);"), "00000", None),
        (block("probe_source CURSOR(a int, b probe_source.a%TYPE) FOR VALUES(a,b);",
               "OPEN probe_source(1,2);"), "00000", None),
        (block("probe_source CURSOR(a int, b probe_source.id%TYPE) FOR VALUES(a,b);",
               "OPEN probe_source(1,2);"), "00000", None),
        (block("probe_source CURSOR(a int, b probe_source.missing%TYPE) FOR VALUES(a,b);"),
         "42601", "postgresql.42601"),
        (block("r probe_source%ROWTYPE NOT NULL;"), "22004", "postgresql.22004"),
        (block("r probe_source%ROWTYPE NOT NULL := NULL;"), "22004", "postgresql.22004"),
        (block("r probe_source%ROWTYPE NOT NULL := ROW(NULL,NULL);"), "00000", None),
        (block('r probe_source%ROWTYPE COLLATE "C";'), "42804", "postgresql.42804"),
        (block("r CONSTANT probe_source%ROWTYPE;", "r.id := 12;"), "22005", "postgresql.22005"),
        (block("r probe_source%ROWTYPE := ROW(1,NULL); s probe_source%ROWTYPE := r;",
               "ASSERT s.id = 1;"), "00000", None),
        (block("c CURSOR(a integer, b a%TYPE) FOR VALUES(a,b);", "OPEN c(b := 2, a := 1);"), "00000", None),
        (block("c CURSOR(a probe_source.id%TYPE, a text) FOR VALUES(1);"), "42601", "postgresql.42601"),
        (block("c CURSOR(a probe_source.missing%TYPE) FOR VALUES(1);"), "42601", "postgresql.42601"),
        (block("c CURSOR(r probe_source%ROWTYPE) FOR SELECT r.tag;", "OPEN c(ROW(1, 'two'));"), "00000", None),
        (block(cursor, "OPEN c;"), "42601", "plpgsql_cursor_arguments"),
        (block(cursor, "OPEN c(1,2);"), "42601", "plpgsql_cursor_arguments"),
        (block(cursor, "OPEN c(m := 1);"), "42601", "plpgsql_cursor_arguments"),
        (block(cursor, "OPEN c(a);"), "42703", "column_binding"),
        (block(cursor, "DECLARE n text; BEGIN OPEN c(3); END;"), "00000", None),
    ]
    for text, state, code in examples:
        original, _ = check_pair(binary, path, text, "invalid" if code else "valid", code)
        for source in (text, original["canonical"]):
            native(db, source, state)

    held = [
        (block("r probe_source%ROWTYPE := ROW(2);", "ASSERT r.id = 2;"), "00000", "plpgsql_row_width"),
        (block("r probe_source%ROWTYPE := (SELECT ROW(1,NULL));"), "00000", "plpgsql_row_initializer"),
        (block("r absent%ROWTYPE DEFAULT NULL;"), "42P01", "plpgsql_row_type"),
        (block("c CURSOR(a absent%ROWTYPE) FOR SELECT a.id;"), "42P01", "plpgsql_row_type"),
    ]
    for col in ("tableoid", "ctid", "xmin", "xmax", "cmin", "cmax"):
        text = block(f"c CURSOR(arg probe_source.{col}%TYPE) FOR VALUES(arg);")
        held.append((text, "00000", "plpgsql_type_reference"))
    held.append((block("c CURSOR(arg pg_catalog.pg_class.tableoid%TYPE) FOR VALUES(arg);"),
                 "00000", "plpgsql_type_reference"))
    for text, state, code in held:
        original, _ = check_pair(binary, path, text, "unsupported", code)
        for source in (text, original["canonical"]):
            native(db, source, state)
    print("Scope and error checks", len(examples), "deferred", len(held))


def routines(binary, db, path):
    for text, invocation in [
        ("CREATE FUNCTION public.f() RETURNS boolean LANGUAGE plpgsql AS $$ "
         "DECLARE r CONSTANT public.probe_source%ROWTYPE := ROW(7,'abc'); "
         "BEGIN RETURN r.id = 7; END $$", "SELECT public.f()"),
        ("CREATE PROCEDURE public.p() LANGUAGE plpgsql AS $$ DECLARE n integer; "
         "c CURSOR(a public.probe_source.id%TYPE) FOR VALUES (a); "
         "BEGIN OPEN c(3); FETCH c INTO n; CLOSE c; ASSERT n = 3; END $$", "CALL public.p()"),
    ]:
        item, _ = check_pair(binary, path, text, "valid", stored=True)
        for source in (text, item["canonical"]):
            with db.transaction(force_rollback=True):
                db.execute(source)
                result = db.execute(invocation)
                if invocation.startswith("SELECT"):
                    require(result.fetchall() == [(True,)], text)
    print("Stored definitions and invocations", 2)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--local-bin", type=Path, required=True)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--baseline", action="store_true")
    args = parser.parse_args()
    data = PROBE.read_bytes()
    require(sha256(data).hexdigest() == "d37a886a3a28686102e3236584a9e9ff1fbe923dfa5ae62cd146629f7e4a2903",
            "unreviewed declaration probe")
    probe = json.loads(data)
    with TemporaryDirectory() as tmp, local_cluster(args.local_bin) as db:
        path = Path(tmp) / "catalog.json"
        path.write_text(json.dumps(probe["schema"]))
        require(db.info.server_version == 160015, "expected PostgreSQL 16.15")
        for statement in probe["nativeSetup"]:
            db.execute(statement)
        compare(args, db, path, probe["cases"])
        if not args.baseline:
            matrix(args.binary, db, path)
            boundaries(args.binary, db, path)
            routines(args.binary, db, path)


if __name__ == "__main__":
    main()
