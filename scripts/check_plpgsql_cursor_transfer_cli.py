#!/usr/bin/env python3
"""PL/pgSQL dynamic command heads, literal VALUES scans and result consumers."""
import argparse
import hashlib
import json
from pathlib import Path
import re
from tempfile import TemporaryDirectory

from check_assurance_cli import EXE, EXIT_CODES, invoke
from check_plpgsql_cursor_entry_cli import PLANNER, sources
from check_postgresql_cli import connection, sql_literal
from check_procedure_call_cli import canonical, native

# sources() independently checks the corresponding vendored SQL digests.
CANONICAL = {
    21: "2108e1dfd5816bd8a59c8a4d61c61988918011bd2377db779d869869035b3bf2",
    10: "3896804d9b0d42f77a78a688ee0348e87081ed737a82315a2f0cf192f200181d",
    13: "ad8ea16a6774e88951e91f0687c61369167b203dd5a6a8ca850368ab01ce798f",
    37: "e39af400255c853798ae884801b836755e430e072262088331db18f3b6c2b014",
    80: "bae2906e6094cd2ca175d384ed9e1888de4cbcf207d1cf4671431f7329eea205",
    91: "7035f349c8fa3ed4457fa02c3b5e11a84bee060128597d6dc677a6dc977f7a47",
    103: "429ec9b7b5940d3d94a0a0d17692da2b03822e538cba8bda07e10c71ede38623",
    16: "67b4f88db127fb01998c497bfa3f1879fc6984dd9ef5d45ded85e96b675a004d",
    32: "03992e175c2347107c16e32263941c82effd37a002cb4e8a2ac58c6383674472",
    'hash_join_batches': "ec874dc3bc1133edc1d6b39ee41320768908cbc940299de9a9ffd875bb4d7653",
    7: "e50d9e7889f07dd4496713f9369a1d7c6f9d5af4f08bdb3b74e9b53757a0a299",
    891: "39b6d47156db5a16a4b255a6dd906294be5271240adeaeb53bacbbf68c1b64f7",
    639: "366426894f856fc3a19035c9dba93c0cbcc28e7f3ce263eb0be2da655a48de5c",
    'check_estimated_rows': "96e65b770ba0a37717b7b6c5ce6bca9b5988f187f66489e815cc37149808246e",
}
ANALYZE = "explain (analyze, costs off, summary off, timing off) "
JSON_PLAN = "EXPLAIN (ANALYZE, FORMAT json) "
HASH = "hash_join_batches"
EST = "check_estimated_rows"
PROJECTIONS = {80: ("off", "on"), 91: ("off", "on"), 103: ("on", "off")}
HEADS = {
    21: ("argument", "", "foreign-file"),
    10: ("argument", "", "discard"),
    13: ("argument", "", "number-filter"),
    37: ("argument", "", "json-accumulator"),
    80: ("concat", JSON_PLAN, "return-plan"),
    91: ("argument", "", "return-text"),
    103: ("argument", "", "return-text"),
    16: ("concat", ANALYZE, "sort-memory"),
    32: ("concat", "explain (analyze, costs off, summary off, timing off, format 'json') ", "plan-traversal"),
    HASH: ("concat", "explain (analyze, format 'json') ", "function-lookup"),
    7: ("format", ANALYZE, "memoize"),
    891: ("concat", "explain (analyze, timing off, summary off, costs off) ", "merge"),
    639: ("format", ANALYZE, "parallel"),
    EST: ("format", "explain analyze ", "row-estimates"),
}
INTEGER = "VALUES (8),(-4),(NULL::integer),(3)"
SORTED = "VALUES (3),(1),(NULL::integer),(2) ORDER BY 1 NULLS FIRST"
DESCENDING = "VALUES (3),(NULL::integer),(2) ORDER BY 1 DESC NULLS LAST"
WORDS = "VALUES ('Z'::text),('A'::text),(NULL::text) ORDER BY 1 DESC NULLS LAST"
SINGLE = "VALUES (NULL::text)"
FILE = ("VALUES ('en Foreign File: /a/b.x Foreign File: /c/d.z'::text),"
        "('Foreign File: x/Foo.csv'::text),('Foreign File: /x/y.z'::text),(NULL::text)")
FILTER = ("VALUES ('Planning:'::text),('  Buffers: shared hit=17'::text),"
          "('x-54d 90kBfoo -22 -33kB 24-31 foo1_1 1kg 12.34'::text),"
          "('Plan 10 rows 20kB'::text),(NULL::text)")
SCAN = 'Values Scan on "*VALUES*" (actual rows=4 loops=1)'
HEADER = "Sort (actual rows=4 loops=1)"
SORT_TAIL = "  ->  " + SCAN
KEY = "  Sort Key: column1 NULLS FIRST"
MEM = "  Sort Method: quicksort  Memory: "


def rows(*values):
    return {"rows": [[x] for x in values]}


# Counts refer to the underlying projection, before a consumer can skip or
# emit rows. Each SQL literal is used only with its pinned, reviewed helper.
CASES = [
    (21, INTEGER, 4, rows("8", "-4", None, "3")),
    (21, SORTED, 4, rows(None, "1", "2", "3")),
    (21, DESCENDING, 3, rows("3", "2", None)),
    (21, WORDS, 3, rows("Z", "A", None)),
    (21, FILE, 4, rows("en Foreign File: .../d.z", "Foreign File: x/Foo.csv", "Foreign File: .../y.z", None)),
    (21, "SELECT 'Foreign File: /var/path/review.csv'::text", 1, rows("Foreign File: .../review.csv")),
    (10, INTEGER, 4, {"void": True}),
    (10, SINGLE, 1, {"void": True}),
    (13, FILTER, 5, rows("x-54d NkBfoo N -NkB NN foo1_1 1kg N.N", "Plan N rows NkB", None)),
    (13, INTEGER, 4, rows("N", "N", None, "N")),
    (13, "SELECT 'Planning:'::text", 1, rows()),
    (13, "VALUES ('Buffers: bare'::text),(' Buffers: skip'::text)", 2, rows("Buffers: bare")),
    (13, "VALUES (true),(false),(NULL::boolean)", 3, rows("true", "false", None)),
    (37, "VALUES ('[1,2,'::text),('null, -32]'::text)", 2, rows("[0, 0, null, 0]")),
    (37, "VALUES ('true'::text),(NULL::text),('false'::text)", 3, rows(None)),
    (37, "SELECT 'not json'::text", 1, {"sqlstate": "22P02"}),
    (37, "VALUES (true),(false)", 2, {"sqlstate": "22P02"}),
    (37, "VALUES ('null'::text)", 1, rows("null")),
    (80, INTEGER, 4, {"planNode": "Values Scan"}),
    (80, SORTED, 4, {"planNode": "Sort"}),
    (80, SINGLE, 1, {"planNode": "Result"}),
    (91, WORDS, 3, rows("Z", "A", None)),
    (91, INTEGER, 4, {"sqlstate": "42804"}),
    (103, WORDS, 3, rows("Z", "A", None)),
    (103, SINGLE, 1, rows(None)),
    (103, "VALUES (true),(false)", 2, {"sqlstate": "42804"}),
    (16, INTEGER, 4, rows(SCAN)),
    (16, SORTED, 4, rows(HEADER, KEY, MEM + "NNkB", SORT_TAIL)),
    (16, SINGLE, 1, rows("Result (actual rows=1 loops=1)")),
    (32, SORTED, 4, rows("[]")),
    (32, INTEGER, 4, rows("[]")),
    (HASH, INTEGER, 4, {"sqlstate": "42883"}),
    (HASH, "SELECT 2", 1, {"sqlstate": "42883"}),
    (7, INTEGER, 4, rows(SCAN.replace("loops=1", "loops=N"))),
    (7, SINGLE, 1, rows("Result (actual rows=1 loops=N)")),
    (891, INTEGER, 4, rows(SCAN)),
    (891, SORTED, 4, rows(HEADER, KEY, MEM + "xxx", SORT_TAIL)),
    (639, INTEGER, 4, rows('Values Scan on "*VALUES*" (actual rows=N loops=N)')),
    (639, SINGLE, 1, rows("Result (actual rows=N loops=N)")),
    (EST, SORTED, 4, {"rows": [["4", "4"]]}),
    (EST, DESCENDING, 3, {"rows": [["3", "3"]]}),
    (EST, SINGLE, 1, {"rows": [["1", "1"]]}),
]


def args(key, sql):
    return [sql, True] if key == 7 else [sql]


def lookup(definition):
    public = re.sub(r"(?i)(function\s+)", r"\1public.", definition, count=1)
    assert public != definition
    return {
        "routineRegistry": {"searchPath": ["pg_catalog", "public"], "definitions": [public]},
        "plpgsqlRoutineAbsence": {"name": "find_hash", "visibleType": False,
                                  "publicUsage": True, "complete": True},
    }


def variants(key, definition):
    yield {"tables": []}, "open", None
    for label, text, count, expected in CASES:
        if label != key:
            continue
        schema = dict(tables=[], routineInvocationArguments=args(key, text))
        if key in PROJECTIONS:
            schema["plpgsqlPlannerSettings"] = PLANNER
        elif key == HASH:
            schema.update(lookup(definition))
        yield schema, "applied", (text, count, expected)
    if key in (7, 639):
        yield dict(tables=[], routineInvocationArguments=args(key, SORTED)), "guard", None
    if key in PROJECTIONS:
        yield dict(tables=[], routineInvocationArguments=[INTEGER]), "guard", None
    if key == HASH:
        for missing in ({}, {"complete": False}, {"visibleType": True}, {"name": "different"}):
            schema = dict(tables=[], routineInvocationArguments=[INTEGER])
            if missing:
                schema.update(lookup(definition))
                schema["plpgsqlRoutineAbsence"].update(missing)
            yield schema, "guard", None
    if key in (16, 32, EST):
        for q in ["VALUES (1, 2), (3, 4)", "SELECT a FROM unresolved_relation"]:
            yield dict(tables=[], routineInvocationArguments=[q]), "guard", None


def probe(pg, key, name, text, case):
    q, _, expected = case
    parameters = ", ".join("true" if a is True else sql_literal(a) for a in args(key, q))
    call = f"{name}({parameters})"
    if key in (HASH, EST):
        read = f"SELECT json_build_array(x::text,y::text) FROM {call} t(x,y)"
    elif key == 80:
        read = f"SELECT json_build_array(x->0->'Plan'->>'Node Type') FROM {call} t(x)"
    elif key == 10:
        read = "SELECT " + call
    else:
        read = f"SELECT json_build_array(x::text) FROM {call} t(x)"
    if key in PROJECTIONS and "sqlstate" not in expected:
        read += "; SHOW enable_seqscan; SHOW enable_bitmapscan"
    cmd = ("BEGIN; SET LOCAL search_path TO public,pg_catalog; " + text.rstrip(";") +
           "; SET LOCAL search_path TO pg_catalog,public; SET LOCAL jit=off; "
           "SET LOCAL work_mem='4MB'; SET LOCAL transaction_read_only=on; " + read + "; ROLLBACK;")
    output = native(pg, cmd, expected.get("sqlstate"))
    if "sqlstate" in expected:
        return
    lines = output.splitlines()
    if key in PROJECTIONS:
        assert tuple(lines[-2:]) == PROJECTIONS[key]
        lines = lines[:-2]
    if key == 10:
        assert not lines
        return
    rows = [[expected["planNode"]]] if key == 80 else expected["rows"]
    assert [json.loads(row) for row in lines] == rows, (key, q, output, rows)


def verify(path, key, sql, schema, mode, case):
    from check_plpgsql_creation_actions_cli import check_registration
    path.write_text(json.dumps(schema))
    flags = ["--schema", str(path)]
    original = "plpgsql_setting" if key in PROJECTIONS else "plpgsql_dynamic_sql"
    head, lead, consumer = HEADS[key]
    for tier, good, bad in (("contract", "valid", "invalid"), ("checked", "checked", "rejected")):
        proc = invoke(["--assurance", tier, *flags], stdin=sql)
        value = json.loads(proc.stdout)
        assert proc.returncode == EXIT_CODES[value["status"]]
        creation = value.pop("creationAssurance")
        check_registration(EXE, schema, sql, creation)
        assert value["stage"] == "plpgsql-body"
        if mode == "applied":
            q, count, expected = case
            state = expected.get("sqlstate", "00000")
            # An earlier binding certificate on an ordinary text projection
            # stays valid even when the subsequent JSON conversion fails.
            bound = key in (21, 13, 37) and "::text" in q
            if bound:
                assert value["dynamicCommandBinding"] == "invocation"
            else:
                assert "dynamicCommandBinding" not in value
            assert value["status"] == (good if bound or state == "00000" else bad), (key, q, value)
            if state != "00000" and not bound:
                assert value["diagnostic"]["code"] == "postgresql." + state
            proof = value["cursorTransfer"].copy()
            assert proof.pop("conditions")
            settings = {}
            if key in PROJECTIONS and state == "00000":
                seq, bitmap = PROJECTIONS[key]
                settings = dict(enable_seqscan=seq, enable_bitmapscan=bitmap)
            want = dict(stage="function-invocation", inputRows=count, sqlstate=state, consumer=consumer)
            assert proof == {**want, **expected, **settings}, (key, q, proof, want, expected)
        else:
            from plpgsql_body_context import stock_obligation
            pending = stock_obligation(sql, value, "call") if mode == "open" else value
            assert pending["status"] == "unsupported" and pending["diagnostic"]["code"] == original, (key, value)
            assert "cursorTransfer" not in value
            if mode == "open":
                proof = value["staticContract"]
                assert proof["kind"] == "cursor-consumer" and proof["stage"] == "function-invocation"
                assert (proof["operation"], proof["lead"], proof["consumer"]) == HEADS[key]
                assert proof["booleanFlag"] == (key == 7)
                assert proof["invocation"] == "unresolved" and proof["conditions"] and proof["obligations"]
            else:
                assert "staticContract" not in value, (key, value)
        if tier == "contract":
            registration, body = creation, value
        else:
            assert body.get("cursorTransfer") == value.get("cursorTransfer")
            assert body.get("staticContract") == value.get("staticContract")
    typed = invoke(["--postgres-typed", *flags], stdin=sql)
    assert typed.returncode == 0
    entry, = json.loads(typed.stdout)["statements"]
    assert entry["static"] == {**registration, "bodyAssurance": body}
    return body


MUTATIONS = {
    21: ("[a-z.]+", "[a-z]+"),
    10: ("EXECUTE $1;", "EXECUTE $1; RAISE NOTICE 'extra';"),
    13: ("Planning:", "Planning time:"),
    37: ("'0', 'g'", "'1', 'g'"),
    80: ("enable_seqscan = off", "enable_seqscan = invalid"),
    91: ("enable_seqscan = off", "enable_seqscan = invalid"),
    103: ("enable_seqscan = on", "enable_seqscan = invalid"),
    16: ("NNkB", "unknown"),
    32: ("Incremental Sort", "Sort"),
    HASH: ("find_hash(", "hash_join_batches("),
    7: ("Hits: Zero", "Hits: Missing"),
    891: ("xxx", "unknown"),
    639: ("Workers Launched: N", "Workers Requested: N"),
    EST: ("first_row := false", "first_row := true"),
}


def exercise(pg, path):
    assert native(pg, "SHOW server_version_num") == "160015"
    assert native(pg, "SELECT datcollate FROM pg_database WHERE datname = current_database()") == "C"
    assert native(pg, "SELECT NOT EXISTS (SELECT FROM pg_proc WHERE proname = 'find_hash')"
                      " AND NOT EXISTS (SELECT FROM pg_type WHERE typname = 'find_hash')") == "t"
    assert CANONICAL.keys() == HEADS.keys() == MUTATIONS.keys() == {key for key, *_ in CASES}
    src = sources()
    calls = guards = 0
    for key, digest in CANONICAL.items():
        name, source = src[key]
        printed = canonical(source)
        assert hashlib.sha256(printed.encode()).hexdigest() == digest
        for text in (source, printed):
            for schema, mode, case in variants(key, text):
                verify(path, key, text, schema, mode, case)
                if mode == "applied":
                    probe(pg, key, name, text, case)
                    calls += 1
                else:
                    guards += 1
        # Changed definitions exercise only SQLean, never the native backend.
        old, new = MUTATIONS[key]
        assert old in source
        changed = source.replace(old, new)
        for text in (changed, canonical(changed)):
            verify(path, key, text, {"tables": []}, "mutation", None)
            guards += 1
    return calls, guards


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--local-bin", required=True)
    args = parser.parse_args()
    with connection(args) as pg, TemporaryDirectory() as directory:
        calls, guards = exercise(pg, Path(directory) / "schema.json")
    print(f"Checked 14 parameterized PL/pgSQL consumers, {calls} native calls and {guards} open or excluded forms.")


if __name__ == "__main__":
    main()
