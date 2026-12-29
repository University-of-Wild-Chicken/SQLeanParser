#!/usr/bin/env python3
"""Resolve PostgreSQL 16.15 positional polymorphic calls before body checking."""
import argparse
from collections import Counter
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from check_assurance_cli import EXE
from check_initial_database_transitions_cli import local_cluster
from check_polymorphic_nulls_cli import declarations
from check_polymorphic_obligations_cli import typed
from check_postgresql_cli import sql_identifier
from check_postgresql_grammar_cli import require
from check_sql_polymorphic_families_cli import assurance, observe, vectors


def arity(proc):
    if proc["kind"] == "p":
        return len(proc.get("parameterLayout", {}).get("modes", proc["args"]))
    return len(proc["args"])


def expanded(proc):
    return bool(proc.get("parameterLayout", {}).get("variadic"))


def tails(count):
    for t in ("integer", "bigint", "numeric", "real", "double precision", "date", "time", "interval",
              "uuid", "json", "jsonb", "name", "text", "varchar", "bit", "varbit", "character",
              "timestamp", "int4multirange", "int4range", "bytea", "boolean", "integer[]", "uuid[]",
              "text[]", None):
        yield [t] * (count + 1)
    yield from [[None, "integer", "bigint"], ["integer", "bigint", "smallint"], ["integer", "bigint"],
                ["bigint", "integer"], ["date", "timestamp"], ["name", "text"], ["text", "name"],
                ["text", "varchar"], ["varchar", "text"], ["time", "interval"], [None, "integer[]"],
                [None, "integer", "text"], ["integer", None], ["integer", "integer", None],
                ["integer", None, None], ["integer[]", "integer[]"], ["integer[]", "bigint[]"],
                ["name", None, None]]


def trials(proc):
    n = arity(proc)
    yield []
    yield ["integer"] * (n - 1)
    yield ["integer"] * (n + 1)
    if proc["kind"] == "p":
        yield ["integer"] + [None] * (n - 1)
        yield [None] * n
    if expanded(proc):
        yield from tails(n)
        if proc["args"][0] == 25:
            yield ["text"]
            for row in tails(n):
                yield ["text"] + row[1:]
        yield ["integer"] * 100
        yield ["integer"] * 101
    if proc["name"] == "dfunc":
        for t in ("integer", None, "name", "text", "uuid", "integer[]", "json", "int4range"):
            yield [t]
            yield [t, None]
        yield [None, "integer"]
        yield ["integer", "bigint"]
        yield ["text", "name"]


def cases(proc):
    seen = set()
    for row in trials(proc):
        if tuple(row) not in seen:
            yield row, None
            seen.add(tuple(row))
    seed = vectors(proc, False)[0]
    row = seed["types"].copy()
    if expanded(proc):
        row[-1] = "integer"
    if proc["kind"] == "p":
        it = iter(row)
        row = [None if m == "o" else next(it) for m in proc.get("parameterLayout", {}).get("modes", proc["args"])]
    if tuple(row) not in seen:
        yield row, seed["expectedRecord"]


def query(proc, row, record):
    name = ".".join(sql_identifier(proc[k]) for k in ("schema", "name"))
    args = ", ".join("NULL" if t is None else "NULL::" + t for t in row)
    if proc["kind"] == "p":
        return f"CALL {name}({args})"
    suffix = ""
    if record:
        suffix = " AS tab(" + ", ".join(sql_identifier(c["name"]) + " " + c["type"] for c in record) + ")"
    return f"SELECT * FROM {name}({args}){suffix}"


def compare(binary, path, conn, forms, context, sql):
    path.write_text(json.dumps(context))
    a, b = [observe(conn, q, sql) for q in forms]
    require(a == b, (sql, a, b))
    state = a["sqlstate"]
    reports = []
    for q in forms:
        doc, exe = [assurance(binary, q, tier, path) for tier in ("contract", "checked")]
        require(doc.get("positionalCall") == exe.get("positionalCall") and
                doc.get("routineBodySkipped") == exe.get("routineBodySkipped") and
                doc.get("nonNullBodyDiagnostic") == exe.get("nonNullBodyDiagnostic"), (q, sql, doc, exe))
        if state == "00000":
            require(doc["status"] == "valid" and exe["status"] == "checked" and
                    doc["evidence"] == "declarative-derivation" and exe["evidence"] == "checker-acceptance",
                    (q, sql, doc, exe))
        else:
            require(doc["status"] == "invalid" and exe["status"] == "rejected" and
                    doc["diagnostic"] == exe["diagnostic"] and doc["diagnostic"]["code"] == "postgresql." + state,
                    (q, sql, doc, exe, a))
        reports.append(doc)
    require(reports[0] == reports[1], (sql, reports))
    return reports[0], a


def positional(binary, path, conn, proc, forms, row, record):
    context = dict(tables=[], routinePositionalTypes=row)
    if record:
        context["plpgsqlExpectedRecord"] = record
    sql = query(proc, row, record)
    doc, native = compare(binary, path, conn, forms, context, sql)
    state = native["sqlstate"]
    stage = doc["positionalCall"]["stage"]
    detail = doc["positionalCall"]
    if proc["name"] in ("dfunc", "myleast") and len(row) <= 1:
        for q in forms:
            require(typed(binary, q, path)["static"] == doc, (sql, doc))
    require(detail["supplied"] == len(row), detail)
    if stage in ("argument-count", "arity", "candidate-lookup", "argument-resolution", "variadic-packing"):
        expected = {"argument-count": "54023", "arity": "42883", "candidate-lookup": "42883",
                    "argument-resolution": "42804", "variadic-packing": "42704"}[stage]
        require(detail["sqlstate"] == expected == state and "inputTypes" not in detail, (sql, detail, native))
        if state == "42883":
            require(native["primary"].startswith(("function public.", "procedure public.")), native)
    elif expanded(proc):
        n = len(row) - len(proc["args"]) + 1
        require(stage == "packed" and detail["variadicElements"] == n > 0 and
                detail["inputTypes"][-1] == detail["elementType"] + "[]", (sql, detail))
        # Confirm the inferred element independently by comparing the
        # native expanded result with an explicit non-NULL packed array.
        # A null array would suppress the MIN error for a STRICT function.
        values = ["NULL" if t is None else "NULL::" + t for t in detail["inputTypes"][:-1]]
        values.append("VARIADIC ARRAY[" + ", ".join(["NULL"] * n) + "]::" + detail["inputTypes"][-1])
        packed = "SELECT * FROM public." + sql_identifier(proc["name"]) + "(" + ", ".join(values) + ")"
        for q in forms:
            require(observe(conn, q, packed) == native, (sql, packed, native))
        if state == "42883":
            require(native["primary"].startswith("function min("), (sql, native))
    else:
        require(stage == "positional" and detail["defaultsUsed"] == arity(proc) - len(row) and
                detail["outputPlaceholders"] == arity(proc) - len(proc["args"]) and
                len(detail["inputTypes"]) == len(proc["args"]), (sql, detail))
        if detail["defaultsUsed"] and len(proc["args"]) == 1:
            require(detail["inputTypes"] == ["text"] and native["rows"] == [["Hello, World"]], (doc, native))
    return stage, state


def typed_nulls(proc):
    if proc["name"] == "sum3":
        values = {"bytea": "''", "time": "'01:00'", "timetz": "'01:00+00'", "boolean": "true",
                  "json": "'1'", "uuid": "'12345678-1234-1234-1234-123456789123'",
                  "timestamp": "'2000-01-01'", "text": "'a'", "integer": "1"}
        for name, value in values.items():
            for mask in range(8):
                flags = [bool(mask & (1 << j)) for j in range(3)]
                terms = [("NULL" if null else value) + "::" + name for null in flags]
                yield [name] * 3, flags, "SELECT public.sum3(" + ", ".join(terms) + ")"
    if proc["name"] == "myleast":
        for name in ("bytea", "uuid", "int4range", "numrange", "tstzmultirange", "json", "boolean", "jsonb",
                     "bit", "varbit", "integer"):
            for null in (True, False):
                arg = "NULL::" + name + "[]" if null else "ARRAY[NULL::" + name + "]"
                yield [name + "[]"], [null], "SELECT public.myleast(VARIADIC " + arg + ")"


def strict(binary, path, conn, forms, types, flags, sql):
    schema = dict(tables=[], routineInvocationTypes=types, routineInvocationNulls=flags)
    doc, native = compare(binary, path, conn, forms, schema, sql)
    require(doc.get("routineBodySkipped", False) == any(flags), (sql, doc))
    if any(flags):
        require(native["rows"] == [[None]], (sql, native))
    return any(flags), native["sqlstate"]


def operator_calls(proc):
    """Use non-NULL arrays even when an element is itself NULL."""
    name, args = proc["name"], proc["args"]
    if name in ("polyf", "f1") and args == [2283] and "+ 1" in proc["source"]:
        for t in ("bytea", *(prefix + kind for prefix in ("int4", "int8", "num", "date", "ts", "tstz")
                            for kind in ("range", "multirange"))):
            yield [t], f"SELECT public.{name}(NULL::{t})", "42883"
    if name == "ptest6c":
        for t in ("bytea", "timestamp"):
            yield [t, t], f"CALL public.ptest6c(NULL::{t}, NULL::{t})", "42P13"
    if name in ("myleast", "least_accum", "cleast_accum") and expanded(proc):
        prefix = ["bytea"] * (len(args) - 1)
        params = ["NULL::bytea"] * len(prefix) + ["VARIADIC ARRAY[NULL::bytea]"]
        yield prefix + ["bytea[]"], "SELECT public." + name + "(" + ", ".join(params) + ")", "42883"


def guards(binary, path, conn, forms):
    for extra in [dict(routinePositionalTypes=["integer"], routineInvocationTypes=["integer[]"]),
                  dict(routinePositionalTypes=["int[2147483648]"]), dict(routinePositionalTypes=["public.local"]),
                  dict(routinePositionalTypes=["integer"], unrelated=True), dict(routinePositionalTypes=[42]),
                  dict(routinePositionalTypes=None), dict(routinePositionalTypes=["integer"], plpgsqlExpectedRecord=[])]:
        path.write_text(json.dumps(dict(tables=[], **extra)))
        for sql in forms:
            for tier in ("contract", "checked"):
                doc = assurance(binary, sql, tier, path)
                require(doc["status"] == "unsupported" and "positionalCall" not in doc, (extra, doc))
    # The body is STRICT, but no candidate accepts an integer as an array.
    query = "SELECT public.myleast(VARIADIC NULL::integer)"
    for sql in forms:
        require(observe(conn, sql, query)["sqlstate"] == "42883", query)
        for ts, flags in [(["integer"], [True]), (["bytea[]"], []), (["bytea[]"], [False, True])]:
            path.write_text(json.dumps(dict(tables=[], routineInvocationTypes=ts, routineInvocationNulls=flags)))
            for tier in ("contract", "checked"):
                doc = assurance(binary, sql, tier, path)
                require("routineBodySkipped" not in doc and doc["status"] not in ("valid", "checked"), doc)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--local-bin", type=Path, required=True)
    parser.add_argument("--binary", type=Path, default=EXE)
    args = parser.parse_args()
    totals, skips, operators = Counter(), Counter(), Counter()
    declarations_seen = 0
    with TemporaryDirectory() as tmp, local_cluster(args.local_bin) as conn:
        require(conn.execute("SHOW server_version_num").fetchone() == ("160015",), "expected PostgreSQL 16.15")
        path = Path(tmp) / "call.json"
        for lang, proc, forms in declarations(args.binary):
            for types, sql, state in operator_calls(proc):
                context = dict(tables=[], routineInvocationTypes=types)
                _, native = compare(args.binary, path, conn, forms, context, sql)
                require(native["sqlstate"] == state, (sql, native))
                operators[lang, state] += 1
            if lang != "sql":
                continue
            declarations_seen += 1
            for row, record in cases(proc):
                totals[positional(args.binary, path, conn, proc, forms, row, record)] += 1
            for types, flags, sql in typed_nulls(proc):
                skips[strict(args.binary, path, conn, forms, types, flags, sql)] += 1
            if proc["name"] == "myleast":
                guards(args.binary, path, conn, forms)
    require(declarations_seen == 90, declarations_seen)
    require(totals == {("argument-count", "54023"): 7, ("arity", "42883"): 232,
                       ("candidate-lookup", "42883"): 89, ("argument-resolution", "42804"): 8,
                       ("variadic-packing", "42704"): 36, ("packed", "00000"): 187,
                       ("packed", "42883"): 36, ("positional", "00000"): 107,
                       ("positional", "42804"): 8, ("positional", "42883"): 2}, totals)
    require(skips == {(True, "00000"): 74, (False, "00000"): 2,
                      (False, "42883"): 17, (False, "42725"): 1}, skips)
    require(operators == {("sql", "42883"): 30, ("plpgsql", "42883"): 26, ("sql", "42P13"): 2}, operators)
    print("SQL positional calls", totals, "typed STRICT calls", skips, "packed type checks", operators)


if __name__ == "__main__":
    main()
