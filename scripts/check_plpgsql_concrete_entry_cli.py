#!/usr/bin/env python3
"""Exercise caller-selected PL/pgSQL returns and recursive invocations."""
import argparse
import hashlib
import json
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory

from check_assurance_cli import EXE, EXIT_CODES, invoke
from check_postgresql_cli import connection, sql_literal
from check_procedure_call_cli import canonical, native
from check_vendored_postgresql_cli import source_spans, vendored_sources


PINS = {
    ("plpgsql", 3664): "1621fa5f353f5b5a850be5a6aeefe31ee9f1847e5f6b0a5058de92214480f595",
    ("encoding", 100): "92ba4b7b4ac59582300192383d50caee85b9f9be4d5a50a6969becfe5cccacc0",
    ("incremental_sort", 92): "4da7edbf43c5b22d56a319412d9b6c1eed8131dc83251ec03b344883d8f3ff80",
    ("plpgsql", 1834): "8b164b080a4628c672b0ee98ff3ebdb34727157cbd6ce2cc3ff8df6953dfa006",
    ("plpgsql", 1877): "eb2a8a799e1b960d7d6293543c355d6d0ac6ff8b4314b080311d286d3f5e8522",
    ("plpgsql", 1897): "f6dee42a6efb315302f724550e8577c4a651ae25645ecd439b7963d9e19588fa",
    ("incremental_sort", 69): "dfd9a49add15d069d8cfe8fa273f70763d63f82f9b96593ecf8c367f310866b2",
    ("plpgsql", 3367): "3bb7ffcb43dacb6321259f3ab9e18e7ccc33aa2bb23aa6dd00b371717b2d8f14",
    ("plpgsql", 3385): "b0a98f5645f6e8d747919257994aae4412559b68b191beb54b83d75196a27066",
    ("plpgsql", 3587): "88eb2bc3cce7d3cd8742ebbf654df223c18eea65534c806b9a702dc948fd4e51",
    ("plpgsql", 3684): "960fa70e41a7f4e0bb97f022071c0f849b348cd9e347a6efb740b4aa7603e096",
    ("plpgsql", 4182): "10766739aaffdd884893ca180d33d0bb4d4ee7ab3554c283ec4f5b664dace35c",
    ("plpgsql", 4194): "669996bb94c4f6ac75290146891671ba3b657c4ac5e01d05819e629dd4eab94a",
    ("plpgsql", 4237): "10766739aaffdd884893ca180d33d0bb4d4ee7ab3554c283ec4f5b664dace35c",
    ("plpgsql", 4249): "669996bb94c4f6ac75290146891671ba3b657c4ac5e01d05819e629dd4eab94a",
    ("privileges", 1302): "cc1fd2698f008d2761803d69382e859d58972b7f12c5027c376e7d88c932d3c2",
    ("stats_ext", 1657): "0feac6fe464edb0b8d3baa01954ba8007f3ae58f755d52fe2380252f0ef25523",
    ("join_hash", 15): "3db480c55f0d889167c05fbaec3a8b3e68041beca30cd005f8106859040979cd",
    ("plpgsql", 1429): "0b9f056e92c4116db530b3bb90a49d6578a3e08fe69744ad3b35d929a3953d29",
    ("plpgsql", 1526): "4111ba5054a64d3e3221cbb9ec686552263d2f5d99739f78a020034ab48d2bdf",
    ("plpgsql", 1545): "25942e72fa5193ab8d839a28aa0916ed85c819d34523f107e45c8064182ae82f",
    ("plpgsql", 3708): "8549eff12d21311afcb3ec7cde05c9ca5c176c54d86a76af16877ec52c297d0e",
    ("select_parallel", 353): "75ecd7662ed52e7e86c56d3c1a1524645a3572d98bcf0ac497d78dbab0fc4670",
}


ANONYMOUS = {
    PINS["plpgsql", 1545]: dict(stage="function-invocation", scope="all-int4", context="anonymous",
        selector="greater-than", set=False, reachableOids=[[23, 1700, 25], [23, 23, 23]]),
    PINS["select_parallel", 353]: dict(stage="function-invocation", scope="all-int4", context="anonymous",
        selector="first-equal", set=False, reachableOids=[[23]*k for k in (5, 1, 2, 3, 4)]),
}


def programs():
    sources = {}
    for upstream, path, _ in vendored_sources():
        if not upstream.startswith("src/test/regress/sql/"):
            continue
        name = Path(upstream).stem
        if not any(stem == name for stem, _ in PINS):
            continue
        text = path.read_text()
        for kind, start, end in source_spans(text):
            if kind != "sql":
                continue
            line = text.count("\n", 0, start) + 1
            if (name, line) in PINS:
                sql = text[start:end]
                assert hashlib.sha256(sql.encode()).hexdigest() == PINS[name, line]
                assert line not in sources
                sources[line] = sql
    assert len(sources) == len(PINS)
    return sources


def registry(sql):
    public = re.sub(r"(?i)(function\s+)(?=\w+\s*\()", r"\1public.", sql, count=1)
    assert public != sql
    return {"searchPath": ["pg_catalog", "public"], "definitions": [public]}


def verify(path, sql, inputs, state, meta, expected):
    from check_plpgsql_creation_actions_cli import check_registration
    schema = {"tables": [], **meta}
    if inputs is not None:
        schema["routineInvocationArguments"] = inputs
    path.write_text(json.dumps(schema))
    args = ["--schema", str(path)]
    for level, yes, no in [("contract", "valid", "invalid"), ("checked", "checked", "rejected")]:
        run = invoke(["--assurance", level, *args], stdin=sql)
        doc = json.loads(run.stdout)
        want = "unsupported" if state == "outside" else no if state and state != "anonymous" else yes
        assert run.returncode == EXIT_CODES[doc["status"]], (sql, doc)
        if "bodyContext" in doc:
            from plpgsql_body_context import stock_obligation
            assert schema == {"tables": []} and stock_obligation(sql, doc, "call")["status"] == want
        else:
            assert doc["status"] == want, (sql, schema, want, doc)
        assert doc["stage"] == "plpgsql-body"
        creation = doc.pop("creationAssurance")
        check_registration(EXE, schema, sql, creation)
        if state == "anonymous":
            assert doc["recordAlternatives"] == expected and doc["externalConditions"], doc
            assert "concreteInvocation" not in doc and "staticContract" not in doc
        elif state == "outside":
            assert "concreteInvocation" not in doc
            if expected:
                plan = doc["staticContract"]
                assert plan["invocation"] == "unresolved" and plan["stage"] == "function-invocation"
                assert plan["conditions"] and plan["obligations"] and "registration" not in plan
                assert all(plan[k] == v for k, v in expected.items()), plan
                if level == "checked":
                    assert plan == body["staticContract"]
        else:
            if state:
                assert doc["diagnostic"]["code"] == "postgresql." + state, doc
            assert doc["externalConditions"] and "staticContract" not in doc
            assert doc["concreteInvocation"] == {"stage": "function-invocation",
                                                 "selfRegistry": "routineRegistry" in meta, **expected}, doc
        if level == "contract":
            body, registration = doc, creation
    public = invoke(["--postgres-typed", *args], stdin=sql)
    record, = json.loads(public.stdout)["statements"]
    assert record["static"] == {**registration, "bodyAssurance": body}, record


def compare(pg, path, source, inputs, call, output, expected, state=None, notice=None, **meta):
    for sql in (source, canonical(source)):
        verify(path, sql, inputs, state, meta, expected)
        command = ("BEGIN; SET LOCAL DateStyle TO 'ISO, MDY'; SET LOCAL search_path TO public,pg_catalog; "
                   + sql + "; SET LOCAL search_path TO pg_catalog,public; SET LOCAL transaction_read_only=on; " + call + "; ROLLBACK;")
        if notice is not None:
            trace = subprocess.run([*pg, "-XAtq", "-v", "ON_ERROR_STOP=1"], input=command,
                                   text=True, capture_output=True, timeout=30, check=True)
            assert notice in trace.stderr, trace.stderr
        observed = native(pg, command, state)
        if not state:
            assert observed == output, (call, output, observed)


def dates(pg, path, sql):
    assert native(pg, """SELECT NOT EXISTS (SELECT 1 FROM pg_cast
        WHERE castsource='int4'::regtype AND casttarget='date'::regtype)""") == "t"
    for value, result in [(None, None), (690101, "2069-01-01"), (700101, "1970-01-01"),
                          (20200101, "2020-01-01"), (20240229, "2024-02-29"), (99991231, "9999-12-31"),
                          (0, False), (20200230, False), (21000229, False), (20200001, False)]:
        call = f"SELECT coalesce(cast_invoker({'NULL' if value is None else value})::text,'null')"
        expected = {"rule": "date-input"}
        if result is not False:
            expected["date"] = result
        compare(pg, path, sql, [value], call, result or "null", expected,
                "22008" if result is False else None, routineInvocationNulls=[value is None])


def records(pg, path, src):
    for line, name in [(1526, "test_ret_set_rec_dyn"), (1545, "test_ret_rec_dyn")]:
        many = line == 1526
        for n in (1, 11, None):
            high = n == 11
            oids = [23, 23, 23] if high else [23, 1700, 25]
            row = [5, 10, 15] if high else [50, 5, "xxx"]
            expected = {"rule": "record-return", "targetList": True, "set": many,
                        "selectedOids": oids, "selectedFields": row}
            call = f"SELECT {name}({'NULL' if n is None else n})"
            compare(pg, path, src[line], [n], call, "(" + ",".join(map(str, row)) + ")", expected,
                    "0A000" if many else None, routineResultContext="target-list")
    for n, width in [(1, 1), (2, 2), (3, 3), (4, 4), (0, 5), (None, 5)]:
        row = list(range(1, width + 1))
        expected = {"rule": "record-return", "set": False, "selectedOids": [23]*width, "selectedFields": row}
        call = f"make_record({'NULL' if n is None else n})"
        compare(pg, path, src[353], [n], "SELECT " + call, "(" + ",".join(map(str, row)) + ")",
                {**expected, "targetList": True}, routineResultContext="target-list")
        if n in (1, 3, None):
            for types in (["int"]*width, ["int"]*(width+1), ["int"]*(width-1) + ["text"]):
                attrs = [{"name": f"col{k}", "type": ty} for k, ty in enumerate(types)]
                spec = ",".join(a["name"] + " " + a["type"] for a in attrs)
                compare(pg, path, src[353], [n], f"SELECT * FROM {call} AS t({spec})", "|".join(map(str, row)),
                        {**expected, "targetList": False}, None if types == ["int"]*width else "42804",
                        plpgsqlExpectedRecord=attrs)


def recursions(pg, path, src):
    sql = src[1429]
    for a, b in [(-8, 1), (0, None), (1, 3), (4, -2), (5, None), (16, 12)]:
        result = None if b is None else ",".join(map(str, [*range(a, 0, -1), b]))
        call = f"SELECT coalesce(recursion_test({a},{'NULL' if b is None else b}),'null')"
        compare(pg, path, sql, [a, b], call, result or "null",
                {"rule": "countdown", "value": result, "steps": max(0, a)},
                **({"routineRegistry": registry(sql)} if a > 0 else {}))
    assert native(pg, """SELECT oid,proname,proargtypes,prorettype,proretset,proisstrict
        FROM pg_proc WHERE oid IN (3947,3948,3955) ORDER BY oid""") == (
        "3947|json_object_field|114 25|114|f|t\n3948|json_object_field_text|114 25|25|f|t\n"
        "3955|json_array_elements|114|114|t|t")
    hit = {"Node Type": "Hash"}
    bad = {"Plans": None}
    sql = src[15]
    for node, value in [
        (None, None), ({}, None), ({"Plans": []}, None), (hit, hit), ({**hit, **bad}, {**hit, **bad}),
        (bad, False), ({"Plans": {}}, False), ({"Plans": [hit, bad]}, hit), ({"Plans": [bad, hit]}, False),
        ({"Plans": [{"Node Type": "Join"}, {"Plans": [hit]}]}, hit),
        ({"Plans": [{"Node Type": "Other"}, {}]}, None),
        ({"Plans": [{**hit, "index": 1}, {**hit, "index": 2}]}, {**hit, "index": 1}),
    ]:
        raw = None if node is None else json.dumps(node, sort_keys=True, separators=(",", ":"))
        arg = "NULL" if raw is None else sql_literal(raw)
        call = f"SELECT coalesce(find_hash({arg}::json)::text,'null')"
        expected = {"rule": "json-descent"}
        if value is not False:
            expected["value"] = value
        recursive = isinstance((node or {}).get("Plans"), list) and node["Plans"]
        compare(pg, path, sql, [raw], call, json.dumps(value, sort_keys=True, separators=(",", ":")), expected,
                "22023" if value is False else None, **({"routineRegistry": registry(sql)} if recursive else {}))


def comparisons(pg, path, sql):
    def literal(row, types):
        return "ROW(" + ",".join(f"({'NULL' if value is None else value})::{kind}"
                                 for value, kind in zip(row, types, strict=True)) + ")"

    i, s, b = "integer", "smallint", "bigint"
    for op, left, right, types, answer in [
        ("<", [1, 2], [3, 4], [[i, i], [i, i]], True),
        ("<", [1, None], [1, 2], [[i, i], [i, i]], False),
        ("<", [1, 2], [1, None], [[i, i], [i, i]], True),
        ("<", [1, 2], [1, 2, 3], [[i, i], [i, i, i]], None),
        ("<", [1, 2], [2, 2, 3], [[i, i], [i, i, i]], True),
        ("<", [1, 2], [1, 3], [[i, i], [i, b]], None),
        ("<", [1, 2], [2, 3], [[i, i], [i, b]], True),
        ("<", [None, 2], [None, 3], [[s, b], [s, b]], True),
        ("<", [None, 2], [None, 3], [[i, b], [s, b]], None),
        ("<=", [None], [None], [[b], [b]], True),
        (">", [-32768], [0], [[s], [s]], False),
        (">=", [2147483648], [1], [[b], [b]], True),
        ("=", [1, 3], [1, 3], [[s, b], [s, b]], True),
        ("<>", [1, None], [1, 3], [[i, b], [i, b]], True),
        ("=", [1, 2], [2], [[i, i], [i]], False),
    ]:
        variant = sql.replace("$1 < $2", f"$1 {op} $2")
        call = f"SELECT op_leak({literal(left, types[0])},{literal(right, types[1])})"
        expected = {"rule": "composite-comparison", "recordWidths": list(map(len, types))}
        if answer is not None:
            expected["value"] = answer
        compare(pg, path, variant, [left, right], call, "t" if answer else "f", expected,
                "42804" if answer is None else None, plpgsqlRecordArgumentTypes=types)
    for args, types in [
        ([[1], [2]], [[i], []]), ([[1], [2]], [[i], ["text"]]), ([[1], [2]], [[i, i], [i]]),
        ([[32768], [0]], [[s], [s]]), ([None, [2]], [[i], [i]]), ([[True], [2]], [[i], [i]]),
    ]:
        verify(path, sql, args, "outside", {"plpgsqlRecordArgumentTypes": types}, None)
    verify(path, sql, [[1], [2]], "outside", {}, None)
    verify(path, sql, [[1], [2]], "outside", {"routineInvocationNulls": [True, False],
                                              "plpgsqlRecordArgumentTypes": [[i], [i]]}, None)


def absence(callee):
    return {"name": callee, "complete": True, "visibleType": False, "publicUsage": True}


def lookups(pg, path, src):
    assert native(pg, "SELECT has_schema_privilege('public','USAGE')") == "t"
    assert native(pg, "SELECT to_regclass('public.users') IS NULL") == "t"
    cases = [
        (100, "test_encoding('UTF8','case',NULL::bytea)", ["UTF8", "case", None],
         "test_valid_server_encoding", None, {}),
        (92, "explain_analyze_inc_sort_nodes_verify_invariants('SELECT 1')", ["SELECT 1"],
         "explain_analyze_inc_sort_nodes", None, {}),
        (1834, "sp_add_user('example')", ["example"], "sp_id_user", None, {}),
        (1877, "use_refcursor('foo'::refcursor)", ["foo"], "return_unnamed_refcursor", None, {}),
        (1897, "refcursor_test1(NULL::refcursor)", [None], "return_refcursor", None, {}),
        (3367, "stacked_diagnostics_test()", [], "zero_divide", "", {"diagnosticCount": 3}),
        (3385, "stacked_diagnostics_test()", [], "raise_test", "", {"diagnosticCount": 3}),
        (3587, "leaker_1(true)", [True], "leaker_2", "0", {"value": 0}),
        (3587, "leaker_1(NULL)", [None], "leaker_2", "0", {"value": 0}),
        (1302, "unwanted_grant_nofail(7)", [7], "unwanted_grant", "2", {"value": 2}),
        (3684, "error2('input')", ["input"], "error1", None, {}),
        (69, "explain_analyze_inc_sort_nodes_without_memory('SELECT 1')", ["SELECT 1"],
         "explain_analyze_inc_sort_nodes", None, {}),
        *((line, "outer_func(42)", [42], "inner_func", None, {}) for line in (4182, 4237)),
        *((line, "outer_outer_func(42)", [42], "outer_func", None, {}) for line in (4194, 4249)),
    ]
    for line, call, args, name, output, fields in cases:
        assert native(pg, f"""SELECT NOT EXISTS (SELECT FROM pg_proc WHERE proname={sql_literal(name)})
            AND NOT EXISTS (SELECT FROM pg_type WHERE typname={sql_literal(name)})""") == "t"
        sql = src[line]
        expected = {"rule": "closed-callee-lookup", "callee": name, "sqlstate": "42883"}
        variants = [(sql, output, fields)]
        if output is not None:
            variants.append((re.sub(r"(?i)when others then", "WHEN division_by_zero THEN", sql), None, {}))
        if line == 3587:
            variants.append((sql.replace("WHEN others THEN RETURN 0;",
                                          "WHEN undefined_function THEN RETURN 7; WHEN others THEN RETURN 0;"),
                             "7", {"value": 7}))
        for definition, answer, extra in variants:
            compare(pg, path, definition, args, "SELECT " + call, answer,
                    {**expected, "caught": answer is not None, **extra}, "42883" if answer is None else None,
                    notice=({3367: "sqlstate: 42883, message: function zero_divide() does not exist",
                             3385: "message: function raise_test() does not exist"}.get(line) if answer == "" else None),
                    routineRegistry=registry(definition), plpgsqlRoutineAbsence=absence(name))

    sql = src[3587]
    bind = {"routineRegistry": registry(sql)}
    missing = absence("leaker_2")
    for changes in [dict(name="other"), dict(publicUsage=False), dict(visibleType=True), dict(complete=False)]:
        verify(path, sql, [False], "outside", {**bind, "plpgsqlRoutineAbsence": {**missing, **changes}}, None)
    verify(path, sql, [False], "outside", bind, None)
    verify(path, sql, [False], "outside", {"plpgsqlRoutineAbsence": missing}, None)
    verify(path, sql, [0], "outside", {**bind, "plpgsqlRoutineAbsence": missing}, None)
    verify(path, sql, [False], "outside", {"plpgsqlRoutineAbsence": missing,
                                         "routineRegistry": registry(sql.replace("RETURN 1", "RETURN 9"))}, None)


def float8(pg, path, sql):
    assert native(pg, """SELECT NOT EXISTS (SELECT FROM pg_proc WHERE proname='sql_recurse')
        AND NOT EXISTS (SELECT FROM pg_type WHERE typname='sql_recurse')""") == "t"
    meta = {"routineRegistry": registry(sql), "plpgsqlRoutineAbsence": absence("sql_recurse")}
    for n in [None, -2147483648, -3, 0, 1, 2147483647]:
        arg = "NULL" if n is None else str(n)
        call = f"SELECT coalesce(recurse(({arg})::float8)::text,'null')"
        expected = {"rule": "float8-branch"}
        if n is not None and n > 0:
            compare(pg, path, sql, [n], call, None,
                    {**expected, "callee": "sql_recurse", "calleeArgument": n-1}, "42883", **meta)
        else:
            compare(pg, path, sql, [n], call, "null" if n is None else str(n), {**expected, "value": n})
    for inputs, ctx in [([1], {}), ([2147483648], meta), ([-1.5], {}), ([True], {}),
                        ([None], {"routineInvocationNulls": [False]})]:
        verify(path, sql, inputs, "outside", ctx, None)


def guards(path, src):
    for sql in src.values():
        proof = ANONYMOUS.get(hashlib.sha256(sql.encode()).hexdigest())
        verify(path, sql, None, "anonymous" if proof else "outside", {}, proof)
    for q, argv, extras in (
        (3708, [2147483648], {}), (3708, ["20200101"], {}), (3708, [1234], {}),
        (3708, [20200101], {"routineInvocationNulls": [True]}),
        (1526, [1], {}), (1545, [11], {}), (353, [2], {}), (353, [None], {"routineResultContext": "unknown"}),
        (353, [1], {"routineResultContext": "target-list", "plpgsqlExpectedRecord": [{"name": "x", "type": "int"}]}),
        (1429, [3, 2], {}), (1429, [3], {"routineRegistry": registry(src[1429])}),
        (1429, [None, 2], {"routineRegistry": registry(src[1429])}),
        (1429, [2, 8], {"routineRegistry": registry(src[1429].replace("<= 0", "<= 1"))}),
        (15, ['{"Plans":[{}]}'], {}), (15, ['{"Plans":[], "Plans":null}'], {}),
        (15, ['{"Plans":[{}]}'], {"routineRegistry": registry(src[1429])}),
    ):
        verify(path, src[q], argv, "outside", extras, None)


def open_inputs(path, src):
    threshold = {"kind": "record-return", "selector": "greater-than", "limit": 10,
                 "then": [23, 23, 23], "fallback": [23, 1700, 25]}
    plans = {
        1526: dict(threshold, set=True),
        1545: ANONYMOUS[PINS["plpgsql", 1545]],
        353: ANONYMOUS[PINS["select_parallel", 353]],
        3708: {"kind": "date-input", "compactDigits": [6, 8], "nullResult": None},
        1657: {"kind": "composite-comparison", "operator": "<"},
    }
    for line, plan in plans.items():
        for text in (src[line], canonical(src[line])):
            verify(path, text, None, "anonymous" if line in (1545, 353) else "outside", {}, plan)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--local-bin", required=True)
    args = parser.parse_args()
    sources = programs()
    with connection(args) as pg, TemporaryDirectory() as tmp:
        assert native(pg, "SHOW server_version_num") == "160015"
        path = Path(tmp) / "calls.json"
        open_inputs(path, sources)
        dates(pg, path, sources[3708])
        records(pg, path, sources)
        recursions(pg, path, sources)
        comparisons(pg, path, sources[1657])
        lookups(pg, path, sources)
        float8(pg, path, sources[3664])
        guards(path, sources)
    print("PostgreSQL 16.15 matched caller-selected record results, date input, recursion, composite comparison and error recovery")


if __name__ == "__main__":
    main()
