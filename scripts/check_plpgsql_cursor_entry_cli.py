#!/usr/bin/env python3
"""Compare checked dynamic cursor invocations with stock PostgreSQL 16.15."""
import argparse
import hashlib
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from check_assurance_cli import EXE, EXIT_CODES, invoke
from check_postgresql_cli import connection, sql_literal
from check_procedure_call_cli import canonical, native
from check_vendored_postgresql_cli import source_spans, vendored_sources

PINS = {
    ("contrib/file_fdw/sql/file_fdw.sql", 21):
        ("explain_filter", "c6f2bbd0b21d457b91814e34b7c6c039388006d46192d713e8c4296a1dc415cb"),
    ("contrib/test_decoding/sql/rewrite.sql", 10):
        ("exec", "4583d31582ffa6899afff424fc6850f86cd63e24435ec1291005d9986bf1ba8d"),
    ("src/test/regress/sql/explain.sql", 13):
        ("explain_filter", "21c7b827ae3fdb84777044e7d35875880cd2403193655eb13456fa01d472188a"),
    ("src/test/regress/sql/explain.sql", 37):
        ("explain_filter_to_json", "0ffda2d4917ffc48ed2097523b4cea4e27ac67dc9b2d2590dcf26eebab2e0fc4"),
    ("src/test/regress/sql/gin.sql", 80):
        ("explain_query_json", "735b08e59132899335691872a61a39091890f92802ab8ff503a77b83187dd00f"),
    ("src/test/regress/sql/gin.sql", 91):
        ("execute_text_query_index", "073ddbd7d65e8049ff194e423617c823478ba856bba369cd8673667c5213f020"),
    ("src/test/regress/sql/gin.sql", 103):
        ("execute_text_query_heap", "4ce9585dcf913b974cc9ebac6656faa0b2215f89e6020ff1afb7f11763fb02f6"),
    ("src/test/regress/sql/incremental_sort.sql", 16):
        ("explain_analyze_without_memory", "564d96147f531421aee06864389b01251a3d5a73f07a87e3c45e66bdc277e7ff"),
    ("src/test/regress/sql/incremental_sort.sql", 32):
        ("explain_analyze_inc_sort_nodes", "ec6ae93568c128a2f91b1816faebc5b9835c954bfa44371fe7fc05d8fa82a3ae"),
    ("src/test/regress/sql/join_hash.sql", 37):
        ("hash_join_batches", "d69b55fc1db6e8422c215dd5ca38796a1b7fa7907d11702e15b350f56f264643"),
    ("src/test/regress/sql/matview.sql", 236):
        ("mvtest_drop_the_index", "d6f05d537dae56406cbb55954b78258ee23648cf166245a6ac53551fe949ac6e"),
    ("src/test/regress/sql/memoize.sql", 7):
        ("explain_memoize", "46653e89c9292e8abf0af977905e10ea2954d2335fcf60c8e88f7f142455edf6"),
    ("src/test/regress/sql/merge.sql", 891):
        ("explain_merge", "3719ec34482af1fe2f26926681b0c9410dd4aead12393bdb07905a1e97b50120"),
    ("src/test/regress/sql/partition_prune.sql", 639):
        ("explain_parallel_append", "ea183477cdf876c1a45843ec64a8337e066bf1a6ad81fe1dfb7abb38ff34b187"),
    ("src/test/regress/sql/stats_ext.sql", 10):
        ("check_estimated_rows", "bf83d4c82b72156d6d49dbefd8d937dda3ddaf3546895f4d617c4449cc3a16d8"),
}

PLANNER = {"phase": "active", "enable_seqscan": "on", "enable_bitmapscan": "on", "stock": True}
LOOKUP = {"name": "mvtest_drop_idx", "searchPath": ["pg_catalog", "public"],
          "visible": False, "temporary": False, "eventTriggers": False}


def sources():
    out = {}
    for upstream, path, _ in vendored_sources():
        if not any(src == upstream for src, _ in PINS):
            continue
        text = path.read_text()
        for kind, start, end in source_spans(text):
            key = upstream, text.count("\n", 0, start) + 1
            if kind != "sql" or key not in PINS:
                continue
            name, sha = PINS[key]
            sql = text[start:end]
            assert hashlib.sha256(sql.encode()).hexdigest() == sha
            label = name if name in ("hash_join_batches", "check_estimated_rows") else key[1]
            assert label not in out
            out[label] = name, sql
    assert len(out) == len(PINS)
    return out


def verify(path, sql, schema, expected):
    from check_plpgsql_creation_actions_cli import check_registration
    path.write_text(json.dumps(schema))
    args = ["--schema", str(path)]
    for level, valid, invalid in [("contract", "valid", "invalid"), ("checked", "checked", "rejected")]:
        result = invoke(["--assurance", level, *args], stdin=sql)
        doc = json.loads(result.stdout)
        state = expected and expected.get("sqlstate")
        want = "unsupported" if expected is None else invalid if state else valid
        assert result.returncode == EXIT_CODES[doc["status"]], (sql, doc)
        if "bodyContext" in doc:
            from plpgsql_body_context import stock_obligation
            assert schema == {"tables": []} and stock_obligation(sql, doc, "call")["status"] == want
        else:
            assert doc["status"] == want, (sql, schema, want, doc)
        assert doc["stage"] == "plpgsql-body"
        creation = doc.pop("creationAssurance")
        check_registration(EXE, schema, sql, creation)
        if expected is None:
            assert "dynamicInvocation" not in doc
        else:
            if state:
                assert doc["diagnostic"]["code"] == "postgresql." + state
            assert doc["externalConditions"]
            assert doc["dynamicInvocation"] == {"stage": "function-invocation", **expected}, doc
        if level == "contract":
            registration, body = creation, doc
    result = invoke(["--postgres-typed", *args], stdin=sql)
    entry, = json.loads(result.stdout)["statements"]
    assert entry["static"] == {**registration, "bodyAssurance": body}, entry


def compare(pg, path, src, line, args, consumer, *, state=None, **fields):
    name, source = src[line]
    schema = {"tables": [], "routineInvocationArguments": args}
    if consumer == "drop-index":
        schema["plpgsqlIndexLookup"] = LOOKUP
    if consumer == "return-query":
        schema["plpgsqlPlannerSettings"] = PLANNER
    expected = {"consumer": consumer, **fields}
    if state:
        expected["sqlstate"] = state
    def literal(a):
        if isinstance(a, bool):
            return str(a).lower()
        return "NULL" if a is None else sql_literal(a)
    call = name + "(" + ",".join(map(literal, args)) + ")"
    inspect = "SELECT * FROM " + call
    if "planNode" in fields:
        inspect = "SELECT explain_line->0->'Plan'->>'Node Type' FROM " + call
    elif consumer == "drop-index":
        inspect = f"SELECT {call}::text"
    if consumer == "return-query":
        inspect += "; SHOW enable_seqscan; SHOW enable_bitmapscan"
    for sql in (source, canonical(source)):
        verify(path, sql, schema, expected)
        control = ("BEGIN; SET LOCAL search_path TO public, pg_catalog; " + sql
                   + "; SET LOCAL search_path TO pg_catalog, public; SET LOCAL jit=off; ")
        if consumer != "drop-index":
            control += "SET LOCAL transaction_read_only=on; "
        output = native([*pg, "-P", "null=<null>"], control + inspect + "; ROLLBACK;", state)
        if state:
            continue
        if "rows" in fields:
            observed = "\n".join("|".join("<null>" if x is None else x for x in row) for row in fields["rows"])
        elif "planNode" in fields:
            observed = fields["planNode"]
        elif "value" in fields:
            observed = str(fields["value"]).lower()
        else:
            assert fields["void"]
            observed = ""
        if consumer == "return-query":
            observed += "\n" + fields["enable_seqscan"] + "\n" + fields["enable_bitmapscan"]
        assert output == observed, (sql, args, output, observed)


def filters(pg, path, src):
    for line, integer in [(21, "7"), (13, "N"), (37, "0")]:
        compare(pg, path, src, line, ["SELECT 3+4"], "cursor", rows=[[integer]])
        compare(pg, path, src, line, ["SELECT -1"], "cursor", rows=[["-1" if line == 21 else integer]])
        compare(pg, path, src, line, ["SELECT CAST(NULL AS integer)"], "cursor", rows=[[None]])
        compare(pg, path, src, line, ["SELECT true"], "cursor", rows=[["true"]])
        if line == 37:
            compare(pg, path, src, line, ["SELECT 0 WHERE false"], "cursor", state="22P02")
        else:
            compare(pg, path, src, line, ["SELECT 0 WHERE false"], "cursor", rows=[])
    for text, value in [("SELECT 2*9", "18"), ("SELECT 17/3", "5"), ("SELECT 7-11", "-4")]:
        compare(pg, path, src, 21, [text], "cursor", rows=[[value]])
    for text in ["SELECT 42", "", "SELECT 'ok'::text"]:
        compare(pg, path, src, 10, [text], "discard", void=True)
    for text, state in [(None, "22004"), ("SELECT (", "42601"), ("SELECT 2 / 0", "22012")]:
        compare(pg, path, src, 10, [text], "discard", state=state)


def plans(pg, path, src):
    for line in (16, 7, 891, 639):
        extra = [True] if line == 7 else []
        loop = "N" if line in (7, 639) else "1"
        for q, value in [("SELECT 2", "1"), ("SELECT 0 WHERE false", "0")]:
            row = "N" if line == 639 else value
            result = [[f"Result (actual rows={row} loops={loop})"]]
            if value == "0":
                result.append(["  One-Time Filter: false"])
            compare(pg, path, src, line, [q, *extra], "cursor", rows=result)
    compare(pg, path, src, 7, ["SELECT true", False], "cursor", rows=[["Result (actual rows=1 loops=N)"]])
    compare(pg, path, src, 7, [None, False], "cursor", state="42601")
    for q in ["SELECT 11", "SELECT 7 WHERE false"]:
        compare(pg, path, src, 32, [q], "strict-json", rows=[["[]"]])
    compare(pg, path, src, 32, [None], "strict-json", state="22004")
    compare(pg, path, src, 32, [""], "strict-json", state="42601")
    for q, count in [("SELECT 2", "1"), ("SELECT 2 WHERE false", "0")]:
        compare(pg, path, src, "check_estimated_rows", [q], "cursor", rows=[["1", count]])
    compare(pg, path, src, "check_estimated_rows", [None], "cursor", state="42601")
    for line in (21, 13, 37, 16, 32, 7, 891, 639, "hash_join_batches", "check_estimated_rows"):
        extra = [True] if line == 7 else []
        consumer = "strict-json" if line == 32 else "cursor"
        for text, state in [("SELECT 1 / 0", "22012"), ("SELECT 2147483647 + 1", "22003")]:
            compare(pg, path, src, line, [text, *extra], consumer, state=state)


def settings(pg, path, src):
    assert native(pg, "SHOW enable_seqscan; SHOW enable_bitmapscan") == "on\non"
    for line, seq, bitmap in [(80, "off", "on"), (91, "off", "on"), (103, "on", "off")]:
        effects = {"enable_seqscan": seq, "enable_bitmapscan": bitmap}
        compare(pg, path, src, line, [None], "return-query", state="22004")
        compare(pg, path, src, line, ["SELECT 2 / 0"], "return-query", state="22012")
        if line == 80:
            compare(pg, path, src, line, ["SELECT 41"], "return-query", planNode="Result", **effects)
        else:
            compare(pg, path, src, line, ["SELECT 'ok'::text"], "return-query", rows=[["ok"]], **effects)
            compare(pg, path, src, line, ["SELECT 1"], "return-query", state="42804")
            compare(pg, path, src, line, ["SELECT 1 WHERE false"], "return-query", state="42804")


def absence(pg, path, src):
    assert native(pg, """SELECT to_regclass('mvtest_drop_idx') IS NULL
                        AND NOT EXISTS (SELECT FROM pg_event_trigger)""") == "t"
    compare(pg, path, src, 236, [], "drop-index", absent="mvtest_drop_idx", value=True)
    name, sql = src[236]
    altered = sql.replace("IF EXISTS ", "")
    assert altered != sql
    compare(pg, path, {236: (name, altered)}, 236, [], "drop-index", state="42704")


def guards(path, src):
    for _, sql in src.values():
        verify(path, sql, {"tables": []}, None)
    for line, args, extra in [
        (16, ["SELECT 1 FROM unbound_relation"], {}),
        ("hash_join_batches", ["SELECT 2"], {}),
        (16, [1], {}), (32, ["SELECT 1"], {"routineInvocationNulls": [True]}),
        (7, ["SELECT 1"], {}), (7, ["SELECT 1", 1], {}),
        (91, ["SELECT 1"], {}), (103, ["SELECT 1"], {"plpgsqlPlannerSettings": {**PLANNER, "stock": False}}),
        (236, [], {}), (236, [], {"plpgsqlIndexLookup": {**LOOKUP, "visible": True}}),
        (236, [], {"plpgsqlIndexLookup": {**LOOKUP, "name": "other"}}),
        (236, [], {"plpgsqlIndexLookup": {**LOOKUP, "eventTriggers": True}}),
    ]:
        verify(path, src[line][1], {"tables": [], "routineInvocationArguments": args, **extra}, None)


def exercise(pg, path):
    assert native(pg, "SHOW server_version_num") == "160015"
    src = sources()
    filters(pg, path, src)
    plans(pg, path, src)
    settings(pg, path, src)
    absence(pg, path, src)
    guards(path, src)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--local-bin", required=True)
    args = parser.parse_args()
    with connection(args) as pg, TemporaryDirectory() as tmp:
        exercise(pg, Path(tmp) / "cursor.json")
    print("PostgreSQL 16.15 matched dynamic cursors, command errors, planner changes and absent index lookups")


if __name__ == "__main__":
    main()
