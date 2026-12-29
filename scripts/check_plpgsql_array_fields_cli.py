#!/usr/bin/env python3
"""Check PL/pgSQL composite array writes and reads against PostgreSQL 16.15."""
import argparse
from collections import Counter
from hashlib import sha256
from itertools import product
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from check_plpgsql_perform_sets_cli import EXE, check_pair, local_cluster, native, require, typed


PROBE = (Path(__file__).resolve().parents[1] / "docs/corpus/typed-coverage-v0.37"
         / "2026-12-22-anchored-declarations/array-fields/results.json")


def paths(tree):
    if isinstance(tree, dict):
        if tree.get("constructor") == "assignPath":
            yield tree["target"]
        for child in tree.values():
            yield from paths(child)
    elif isinstance(tree, list):
        for child in tree:
            yield from paths(child)


def replay(args, db, path, cases):
    counts = Counter()
    for case in cases:
        sql = case["sql"]
        native(db, sql)
        before = case["first"]
        if not case["control"] and args.baseline:
            typed(args.binary, path, sql, "in PL/pgSQL body:")
            counts["gap"] += 1
            continue
        if args.baseline:
            item, _ = check_pair(args.binary, path, sql, before["staticStatus"], before["staticCode"])
        else:
            item, _ = check_pair(args.binary, path, sql, "valid")
        native(db, item["canonical"])
        targets = list(paths(item["ast"]))
        if case["control"]:
            require(not targets and item["canonical"] == before["canonical"], case["id"])
            counts[before["staticStatus"]] += 1
        else:
            require(targets and before["typedStatus"] == "typed-unavailable", case["id"])
            for target in targets:
                first, last = target["steps"]
                require(target["name"] in ("a", "A") and "subscripts" in first and "field" in last, target)
            counts["field"] += 1
    expected = {"gap": 12} if args.baseline else {"field": 12}
    require(counts == dict(expected, valid=4, unsupported=4), counts)
    print("Replayed 12 field assignments and 8 controls", counts)


def block(head, body):
    return f"DO $$ DECLARE {head} BEGIN {body} END $$"


def matrix(binary, db, path):
    for table, op, index in product(
            ["probe_source", "public.probe_source"], [":=", "="], ["0", "-2", "i+1", "1][2", "1][1][1][1][1][1"]):
        sql = block(f'"Rows" {table}[]; i int := 1;',
                    f'"Rows"[{index}].id {op} 1; "Rows"[{index}].id := "Rows"[{index}].id+1; '
                    f'ASSERT "Rows"[{index}].id = 2;')
        item, _ = check_pair(binary, path, sql, "valid")
        require(len(list(paths(item["ast"]))) == 2, sql)
        for text in (sql, item["canonical"]):
            native(db, text)
    print("Qualified names, assignment spellings and indices", 20)


def boundaries(binary, db, path):
    decl = "a probe_source[];"
    examples = [
        (decl, "a[1].id := 3; a[2] := a[1]; ASSERT a[2].id = 3;", "00000"),
        (decl, "a[1] := NULL; ASSERT a[1].tag IS NULL;", "00000"),
        (decl, "a[1].tag := NULL; ASSERT a[1].tag IS NULL;", "00000"),
        (decl + " b ALIAS FOR a;", "b[1].id := 3; ASSERT a[1].id = 3;", "00000"),
        (decl, "DECLARE b ALIAS FOR a; BEGIN b[2].id := 2; END; ASSERT a[2].id = 2;", "00000"),
        (decl, "a[1].id := 2; DECLARE a int[]; BEGIN a[1] := 1; END; ASSERT a[1].id = 2;", "00000"),
        ("a int[];", "DECLARE a probe_source[]; BEGIN a[1].id := 3; END; a[1] := 4;", "00000"),
        (decl, "a[1].id := '4'; ASSERT a[1].id = 4;", "00000"),
        (decl + " i int := 1;", "a[i].id := 3; a[a[i].id].id := 4; ASSERT a[3].id = 4;", "00000"),
        ("a int[];", "a[2].id := 3;", "42804"),
        (decl, "a[1].id := 1; DECLARE a text[]; BEGIN a[1].id := 2; END;", "42804"),
        ("a CONSTANT probe_source[];", "a[1].id := 1;", "22005"),
        ("a CONSTANT probe_source[]; b ALIAS FOR a;", "b[1].id := 1;", "22005"),
        ("a probe_source[] NOT NULL;", "NULL;", "22004"),
        (decl, "a[1].missing := 3;", "42703"),
        (decl, "a[1].tableoid := 3;", "42703"),
        (decl, "a[1].id := 'x';", "22P02"),
        (decl, "a[true].id := 1;", "42804"),
        (decl, "a[NULL].id := 1;", "22004"),
        (decl, "a[1:2].id := 1;", "42804"),
        (decl, "a[:1].id := 1;", "42804"),
        (decl, "a[1][1][1][1][1][1][1].id := 1;", "54000"),
    ]
    for head, body, state in examples:
        text = block(head, body)
        status, code = ("valid", None) if state == "00000" else ("invalid", "postgresql." + state)
        item, _ = check_pair(binary, path, text, status, code)
        for sql in (text, item["canonical"]):
            native(db, sql, state)
    print("Array copies, scope, fields, casts and bounds", len(examples))


def nested_and_deferred(binary, db, path):
    schema = json.loads(path.read_bytes())
    schema["tables"].append(dict(schema["tables"][0], name="nested", columns=[dict(name="ids", type="int[]")]))
    extra = path.with_name("nested.json")
    extra.write_text(json.dumps(schema))
    db.execute("CREATE TABLE public.nested(ids int[])")
    for write, state in [
        ("a[1].ids[2] := 5;", "00000"),
        ("a[1].ids[1:2] := ARRAY[1,2];", "00000"),
        ("a[1].ids[NULL] := 5;", "22004"),
        ("a[1].ids[true] := 5;", "42804"),
    ]:
        text = block("a nested[];", write)
        status, code = ("valid", None) if state == "00000" else ("invalid", "postgresql." + state)
        item, _ = check_pair(binary, extra, text, status, code)
        target, = paths(item["ast"])
        first, middle, last = target["steps"]
        require("subscripts" in first and "field" in middle and "subscripts" in last, target)
        for sql in (text, item["canonical"]):
            native(db, sql, state)

    decl = "a probe_source[];"
    cases = [
        ("a nested[];", "a[1].ids[2] := 5; ASSERT a[1].ids[2] = 5;", "00000", "plpgsql_expression"),
        (decl, "a[1].id := 2; ASSERT a.id IS NOT NULL;", "42P01", "plpgsql_expression"),
        (decl, "ASSERT a[1].missing IS NULL;", "42703", "plpgsql_expression"),
        (decl, "ASSERT a[1:2].id IS NOT NULL;", "42809", "plpgsql_expression"),
        (decl, "a[1].id.extra := 2;", "42804", "plpgsql_element_path"),
        (decl, "a[1] := ROW(2);", "22P02", "plpgsql_row_width"),
        (decl, "a[1].id := TRUE;", "22P02", "plpgsql_assignment_cast"),
        (decl, "a[1].tag := 2;", "00000", "plpgsql_assignment_cast"),
        ("a probe_source[] := NULL;", "a[1].id := 2;", "00000", "plpgsql_array_initializer"),
        (decl, "a[1:1] := ARRAY[ROW(1,'a')::probe_source];", "00000", "plpgsql_array_slice"),
    ]
    for head, body, state, code in cases:
        text = block(head, body)
        item, _ = check_pair(binary, extra, text, "unsupported", code)
        for sql in (text, item["canonical"]):
            native(db, sql, state)
    print("Nested array assignments", 4, "explicit deferrals", len(cases))

    # A slice has a whole array as its destination. A local array is
    # declared even when the scalar checker has no invocation descriptor.
    for dest, state, status, code in [
        ("a", "00000", "unsupported", "plpgsql_local_type"),
        ("absent", "42601", "invalid", "plpgsql_foreach_target"),
    ]:
        text = block(decl, f"FOREACH {dest} SLICE 1 IN ARRAY ARRAY[ROW(1,'x')::probe_source] LOOP NULL; END LOOP;")
        item, _ = check_pair(binary, path, text, status, code)
        for sql in (text, item["canonical"]):
            native(db, sql, state)
    print("Declared and undeclared FOREACH slice targets", 2)


def routines(binary, db, path):
    for text, invocation in [
        ("CREATE FUNCTION public.f() RETURNS boolean LANGUAGE plpgsql AS $$ "
         "DECLARE a public.probe_source[]; BEGIN a[1].id := 7; RETURN a[1].id = 7; END $$", "SELECT public.f()"),
        ("CREATE PROCEDURE public.p() LANGUAGE plpgsql AS $$ DECLARE a probe_source[]; "
         "BEGIN a[1].tag := 'abc'; ASSERT a[1].tag = 'abc'; END $$", "CALL public.p()"),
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
    require(sha256(data).hexdigest() == "46faf9f43409c8260c81fce189d554c3ea61d687a833ef7d5e2562115fa35dea",
            "unreviewed composite array probe")
    probe = json.loads(data)
    with TemporaryDirectory() as tmp, local_cluster(args.local_bin) as db:
        path = Path(tmp) / "catalog.json"
        path.write_text(json.dumps(probe["schema"]))
        require(db.info.server_version == 160015, "expected PostgreSQL 16.15")
        for statement in probe["nativeSetup"]:
            db.execute(statement)
        replay(args, db, path, probe["cases"])
        if not args.baseline:
            matrix(args.binary, db, path)
            boundaries(args.binary, db, path)
            routines(args.binary, db, path)
            nested_and_deferred(args.binary, db, path)


if __name__ == "__main__":
    main()
