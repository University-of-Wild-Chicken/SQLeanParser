#!/usr/bin/env python3
"""Polymorphic PostgreSQL 16.15 calls with array identities and shape conflicts."""
import argparse
from collections import Counter
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from check_assurance_cli import EXE
from check_initial_database_transitions_cli import local_cluster
from check_polymorphic_nulls_cli import command, declarations
from check_polymorphic_obligations_cli import typed
from check_postgresql_grammar_cli import require
from check_sql_polymorphic_families_cli import COMMON, FIXED, SIMPLE, assurance, observe

SHAPES = SIMPLE | COMMON
ARRAYS = ["integer[]", "text[]", "date[]", "int4range[]", "numeric[]"]
SCALARS = ["name", "character(4)", "timetz", "bit", "varbit"]


def seed(args, family, elem):
    row = []
    for oid in args:
        if oid in FIXED:
            row.append(FIXED[oid])
        elif SHAPES[oid] == "element":
            row.append(elem if oid in family else "integer")
        elif SHAPES[oid] == "array":
            row.append("integer[]")
        else:
            row.append("int4" + SHAPES[oid])
    return row


def vectors(proc):
    args = proc["args"]
    if any(o not in SHAPES and o not in FIXED for o in args):
        return
    for family in (SIMPLE, COMMON):
        elements = [i for i, oid in enumerate(args) if family.get(oid) == "element"]
        if not elements:
            continue
        for t in ARRAYS + SCALARS:
            row = seed(args, family, t)
            yield "element", row
            for i in range(len(row)):
                mixed = row.copy()
                mixed[i] = None
                if any(mixed[j] for j in elements):
                    yield "element", mixed
    for i, oid in enumerate(args):
        shape = SHAPES.get(oid)
        if shape in ("array", "range", "multirange"):
            for t in SCALARS + ["time", "interval", "varchar(4)"] + (
                    [] if shape == "array" else ["int4range[]", "int4multirange[]"]):
                row = seed(args, {}, "")
                row[i] = t
                yield "shape", row
    # TIME has an implicit cast to INTERVAL, but common scalar type
    # selection refuses the different categories. Array OIDs share a category.
    if len(args) == 2 and all(COMMON.get(o) in ("array", "element") for o in args):
        for x, y in (("time", "interval"), ("interval", "time")):
            yield "category", [t + ("[]" if SHAPES[o] == "array" else "") for t, o in zip((x, y), args)]


def query(proc, row):
    sql = command(proc, row, None)
    # A type vector by itself tests the body of a STRICT addition.
    # Give it nonnull operands. Untyped NULLs still bypass its body.
    if proc["strict"] and None not in row and proc["args"] == [2283, 2283, 2283]:
        literal = {"name": "'one'", "character(4)": "'one'", "timetz": "'03:00+00'",
                   "bit": "B'1'", "varbit": "B'1'"}.get(row[0], "'{}'")
        return sql.replace("NULL::", literal + "::")
    return sql


def native(conn, forms, proc, row):
    sql = query(proc, row)
    a, b = [observe(conn, q, sql) for q in forms]
    require(a == b, (sql, a, b))
    return a


def classify(procedure, result):
    state = result["sqlstate"]
    primary = result.get("primary", "")
    if state == "00000":
        return "ok"
    if state == "42883" and primary.startswith(("function public.", "procedure public.")):
        require("public." + procedure["name"] + "(" in primary and primary.endswith(" does not exist"), result)
        return "lookup"
    for code, start, kind in [("42704", "could not find array type for data type ", "missing-array"),
                              ("42804", "could not determine polymorphic type ", "indeterminate"),
                              ("42883", "operator does not exist: ", "plus"),
                              ("42883", "function min(", "minimum"),
                              ("42P13", "return type mismatch", "result")]:
        if state == code and primary.startswith(start):
            return kind
    raise AssertionError(result)


def compare(binary, path, conn, forms, proc, row):
    expected = native(conn, forms, proc, row)
    event = classify(proc, expected)
    state = expected["sqlstate"]
    path.write_text(json.dumps(dict(tables=[], routineInvocationTypes=row)))
    key = "polymorphicNulls" if None in row else "polymorphicBinding"
    replies = []
    for q in forms:
        a = assurance(binary, q, "contract", path)
        b = assurance(binary, q, "checked", path)
        report = a.get(key)
        require(report == b.get(key), (q, row, a, b))
        if state == "00000":
            require((a["status"], b["status"]) == ("valid", "checked"), (q, row, a, b))
        else:
            require((a["status"], b["status"]) == ("invalid", "rejected")
                    and a["diagnostic"] == b["diagnostic"]
                    and a["diagnostic"]["code"] == "postgresql." + state, (q, row, expected, a, b))
        if event in ("lookup", "missing-array", "indeterminate"):
            stage = "candidate-lookup" if event == "lookup" else "argument-resolution"
            require(report and report["stage"] == stage and report["sqlstate"] == state, (q, row, expected, a))
        elif None in row:
            require(report and report["stage"] == "argument-resolution" and report["sqlstate"] == "00000",
                    (q, row, expected, a))
            # Check reported coercions separately from the implicit native call.
            explicit = command(proc, report["resolvedTypes"], None)
            require(observe(conn, q, explicit) == expected, (q, row, explicit, expected))
        replies.append(a)
    require(replies[0] == replies[1], (row, replies))
    return event


def widening(proc):
    if proc["args"] in ([2283, 2283], [5077, 5077]):
        for x, y in (("integer", "bigint"), ("time", "interval"), ("date", "timestamp")):
            yield [x + "[]", y + "[]"]
            yield [y + "[]", x + "[]"]


def catalog(conn):
    """Check the no-array-of-array premise in the candidate's stock universe."""
    names = ("int2 int4 int8 numeric float4 float8 bool text date timestamp timestamptz uuid json jsonb bytea "
             "name bpchar varchar bit varbit time timetz interval int4range int8range numrange daterange tsrange "
             "tstzrange int4multirange int8multirange nummultirange datemultirange tsmultirange tstzmultirange").split()
    rows = conn.execute(
        "SELECT t.typname,a.typelem=t.oid,a.typarray=0,a.typcategory='A' FROM pg_catalog.pg_type t "
        "JOIN pg_catalog.pg_type a ON a.oid=t.typarray WHERE t.typnamespace='pg_catalog'::regnamespace "
        "AND t.typname = ANY(%s)", [names]).fetchall()
    require(sorted(rows) == sorted((name, True, True, True) for name in names), rows)


def descriptors(binary, path, conn):
    """Check type and collation outside the context of a function return."""
    path.write_text('{"tables":[]}')
    for t in ("name", "character(4)", "varchar"):
        arg = "'two'::" + t
        for expression, types in [("quote_nullable($1)", t)] + [
                (f"{ext}($1,{agg}($2[i])) FROM generate_subscripts($2,1) g(i)", t + "," + t + "[]")
                for ext in ("least", "greatest") for agg in ("min", "max")]:
            sql = "SELECT " + expression
            render = subprocess.run([binary, "--postgres"], text=True, input=sql, check=True,
                                    stdout=subprocess.PIPE).stdout.strip()
            for spelling in (sql, render):
                native_sql = spelling.replace("$1", arg).replace("$2", "(ARRAY[" + arg + "])")
                with conn.transaction(force_rollback=True):
                    conn.execute("CREATE TEMP VIEW array_projection AS " + native_sql, prepare=False)
                    out = conn.execute(
                        "SELECT t.typname,c.collname FROM pg_attribute a "
                        "JOIN pg_type t ON t.oid=a.atttypid JOIN pg_collation c ON c.oid=a.attcollation "
                        "WHERE a.attrelid='pg_temp.array_projection'::regclass AND a.attnum>0"
                    ).fetchall()
                    require(len(out) == 1, (sql, t, out))
                    if expression.startswith("quote_nullable"):
                        selected = conn.execute(
                            "SELECT substring(ev_action::text from 'funcid ([0-9]+)')::regprocedure::text "
                            "FROM pg_rewrite WHERE ev_class='pg_temp.array_projection'::regclass"
                        ).fetchone()
                        require(selected == ("quote_nullable(text)",), (sql, selected))
                # The declarative SELECT profile exposes exact collations.
                result = subprocess.run([binary, "--assurance", "contract", "--schema", path,
                                         "--param-types", types], text=True, input=spelling,
                                        stdout=subprocess.PIPE, check=True)
                value = json.loads(result.stdout)
                require(value["status"] == "valid" and value["outputCollations"] == [out[0][1]]
                        and [c["type"] for c in value["outputColumns"]] == [out[0][0]], (spelling, t, value, out))


def ordered_inputs():
    array = "integer[]"
    for shape in ("anyrange", "anymultirange"):
        yield f"anyelement, anyarray, {shape}", " RETURNS anyelement", "$1", [array, None, None], "42704", "simple"
        yield f"anyelement, {shape}, anyarray", " RETURNS anyelement", "$1", [array, None, None], "42804", "simple"
        args = f"anyelement, {shape}, anycompatible, anycompatiblearray"
        yield args, " RETURNS anyelement", "$1", ["integer", None, array, None], "42704", "compatible"
        yield args, " RETURNS anyelement", "$1", [None, None, array, None], "42804", "simple"
        args = f"anyelement, {shape}, anycompatible"
        yield args, " RETURNS anycompatiblearray", "ARRAY[$3]", ["integer", None, array], "42704", "compatible"
        yield args + ", anycompatiblerange", " RETURNS anyelement", "$1", [
            "integer", None, "integer", None], "42804", "compatible"
    args = "anycompatible, anycompatiblerange"
    yield args + ", OUT x anycompatiblearray", "", "ARRAY[$1]", [array, None], "42704", "compatible"
    yield args, " RETURNS TABLE(x anycompatiblearray)", "ARRAY[$1]", [array, None], "42704", "compatible"
    yield args + ", OUT x anycompatiblearray, OUT y anycompatible", "", "ARRAY[$1], $1", [
        array, None], "42804", "compatible"

    yield "anyelement, anyarray", " RETURNS anynonarray", "$1", [array, None], "42804", "simple"
    args = "anyelement, anyarray, anycompatible"
    yield args, " RETURNS anycompatiblenonarray", "$3", [array, None, array], "42804", "compatible"
    args += ", anycompatiblearray"
    yield args, " RETURNS anynonarray", "$1", [array, None, array, None], "42804", "simple"
    yield args, " RETURNS anycompatiblenonarray", "$3", [array, None, array, None], "42704", "compatible"


def precedence(binary, path, conn):
    # get_array_type and inference of unknown ranges can fail in the same call.
    for args, result, expr, row, state, family in ordered_inputs():
        source = f"CREATE FUNCTION probe_order({args}){result} LANGUAGE sql AS 'SELECT {expr}'"
        a = typed(binary, source)
        canonical = a["canonical"]
        require(a["ast"] == typed(binary, canonical)["ast"], source)
        path.write_text(json.dumps(dict(tables=[], routineInvocationTypes=row)))
        query = "SELECT * FROM probe_order(" + ",".join("NULL::" + v if v else "NULL" for v in row) + ")"
        for sql in (source, canonical):
            actual = observe(conn, sql, query)
            require(actual["sqlstate"] == state, (sql, row, actual))
            if state == "42804" and "because input" in actual["primary"]:
                require(("anycompatible" in actual["primary"]) == (family == "compatible"), (sql, row, actual))
            for tier, status in [("contract", "invalid"), ("checked", "rejected")]:
                doc = assurance(binary, sql, tier, path)
                detail = dict(stage="argument-resolution", sqlstate=state, family=family)
                require(doc["status"] == status and doc["diagnostic"]["code"] == "postgresql." + state and
                        doc["polymorphicNulls"] == detail, (sql, row, doc))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--local-bin", required=True, type=Path)
    parser.add_argument("--binary", type=Path, default=EXE)
    args = parser.parse_args()
    counts, routines = Counter(), Counter()
    with TemporaryDirectory() as tmp, local_cluster(args.local_bin) as conn:
        require(conn.execute("SHOW server_version_num").fetchone() == ("160015",), "expected PostgreSQL 16.15")
        path = Path(tmp) / "types.json"
        catalog(conn)
        precedence(args.binary, path, conn)
        descriptors(args.binary, path, conn)
        for lang, proc, forms in declarations(args.binary):
            seen = set()
            for kind, row in list(vectors(proc)) + [("widen", row) for row in widening(proc)]:
                require(tuple(row) not in seen, (proc, row))
                seen.add(tuple(row))
                event = compare(args.binary, path, conn, forms, proc, row)
                if kind in ("shape", "category"):
                    require(event == "lookup", (kind, proc, row, event))
                counts[event] += 1
            if seen:
                routines[lang] += 1
    require(routines == {"sql": 90, "plpgsql": 17}, routines)
    require(counts == {"ok": 667, "lookup": 1133, "missing-array": 253, "indeterminate": 45,
                       "minimum": 6, "plus": 40, "result": 24}, counts)
    print("Polymorphic arrays, both spellings and tiers", sum(counts.values()), dict(counts), dict(routines))


if __name__ == "__main__":
    main()
