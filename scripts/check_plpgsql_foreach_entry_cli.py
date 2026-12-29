#!/usr/bin/env python3
"""Check typed PL/pgSQL FOREACH snapshots against fresh PostgreSQL 16.15 calls."""
import argparse
import hashlib
import json
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory

from check_assurance_cli import EXE, EXIT_CODES, invoke
from check_plpgsql_body_corpus import SOURCE, statements
from check_plpgsql_foreach_rows_cli import DESCRIPTOR
from check_postgresql_cli import connection
from check_procedure_call_cli import canonical, native

PINS = {
    3965: (
        "1d6e5203da325185c81458e627bebefbce7aca31844baaec6992072e39d22e96",
        "8bdce59ec909f82c34590c0b123277f42d286551c9cb7ddc772c87f77d49792e"),
    3979: (
        "da9bbf476bba975f6848b1378235d02a0b290cb23d54413c26ab86dc3c24102d",
        "8c617cca72aeef3d6ef913162bb9c9397c935cd9a7b03600e688ea09987e9a8c"),
    3994: (
        "273fa8d683dfe4196785ca1fef8884aa1ba2c71ebf4c071bfc0a0ee17ca14481",
        "51e5913aaa6dfa9b0526bb6af1bb298c4f500a7fdd898c68f297cce551acadb6"),
    4009: (
        "10bf209fccfd7cafebc2726fca49006d8ea5f1a3f194d4ee54ef4e0ee96de7d3",
        "d6f9b7cf113b8bc8f267a5bef411ee176c2d4c1d5faa1a2b390592026e659e4c"),
    4029: (
        "2e1e7104813bb805a183657cb1946808dd7f28c2a756a47f214ed769e5f42d82",
        "cd93d772bc877bd9bd7ac8acedad7c891ab9f7ce3368c7d5987cb3e7101c0508"),
    4043: (
        "ddcba423da6ec14bdf70eee75080ab40fd77a1df061beeffe4d868d4117683e3",
        "eb649acd1356dc5db274c1e4666a5ea22041e90cf4481e1c387b485cebbb1b81"),
    4058: (
        "f31c9aebe4a0fdd40d90a4c01bdb2b5d5bcb399842158e2045ae585b8610d8ad",
        "0d3b73c21751bc6e301290e194a73dfb0673f3fb910acd1bf6f05b7da6cbc53c"),
}
TARGETS = {3965: ("integer", 0), 3979: ("integer", 1), 3994: ("integer[]", 1),
           4009: ("integer[]", 2), 4029: ("record", 0), 4043: ("integer,integer", 0),
           4058: ("xy_tuple[]", 1)}


def array(cells, dims=None, lower=None):
    if dims is None:
        dims = [len(cells)] if cells else []
    return dict(cells=cells, dimensions=dims, lowerBounds=lower or [1] * len(dims))


# Row-major cells. A NULL tuple differs from a present tuple of two NULL fields.
NULL = ("NULL::integer[]", None)
EMPTY = ("ARRAY[]::integer[]", array([]))
PAIR_NULL = ("NULL::xy_tuple[]", None)
PAIR_EMPTY = ("ARRAY[]::xy_tuple[]", array([]))
SCALARS = ("ARRAY[1,2]", array([1, 2]))
NULL_CELL = ("ARRAY[NULL]::int[]", array([None]))
MIXED_INT = ("ARRAY[NULL,4,NULL]", array([None, 4, None]))
MATRIX = ("'[0:1][3:4]={{1,NULL},{3,4}}'::integer[]", array([1, None, 3, 4], [2, 2], [0, 3]))
CUBE = ("ARRAY[[[1,2],[3,4]],[[5,6],[7,8]]]", array(list(range(1, 9)), [2, 2, 2]))
ROWS = ("ARRAY[(1,2),(NULL,NULL),(3,4)]::xy_tuple[]", array([[1, 2], [None, None], [3, 4]]))
MIXED = ("ARRAY[NULL::xy_tuple,(2,NULL)::xy_tuple,(3,4)::xy_tuple]",
         array([None, [2, None], [3, 4]]))
GRID = ("""'[0:1][3:4]={{"(1,2)",NULL},{"(2,)","(3,4)"}}'::xy_tuple[]""",
        array([[1, 2], None, [2, None], [3, 4]], [2, 2], [0, 3]))
ALL_NULLS = ("ARRAY[NULL,NULL]::xy_tuple[]", array([None, None]))
CASES = {
    3965: [(NULL, "22004", []), (EMPTY, "00000", []), (MATRIX, "00000", ["1", "<NULL>", "3", "4"])],
    3979: [(NULL, "22004", []), (EMPTY, "2202E", []), (SCALARS, "42804", []),
           (NULL_CELL, "42804", []), (ROWS, "42804", [])],
    3994: [(NULL, "22004", []), (EMPTY, "2202E", []), (SCALARS, "00000", ["{1,2}"]),
           (NULL_CELL, "00000", ["{NULL}"]), (MATRIX, "00000", ["[3:4]={1,NULL}", "[3:4]={3,4}"])],
    4009: [(NULL, "22004", []), (EMPTY, "2202E", []), (SCALARS, "2202E", []),
           (MATRIX, "00000", ["[0:1][3:4]={{1,NULL},{3,4}}"]),
           (CUBE, "00000", ["{{1,2},{3,4}}", "{{5,6},{7,8}}"])],
    4029: [(NULL, "22004", []), (EMPTY, "00000", []), (SCALARS, "42804", []),
           (NULL_CELL, "00000", ["<NULL>"]), (MIXED_INT, "42804", ["<NULL>"]), (PAIR_NULL, "22004", []), (PAIR_EMPTY, "00000", []),
           (ROWS, "00000", ["(1,2)", "(,)", "(3,4)"]), (ALL_NULLS, "00000", ["<NULL>", "<NULL>"]),
           (MIXED, "42804", ["<NULL>"]), (GRID, "42804", ["(1,2)"])],
    4043: [(NULL, "22004", []), (EMPTY, "00000", []), (SCALARS, "42804", []),
           (NULL_CELL, "00000", ["x = <NULL>, y = <NULL>"]),
           (MIXED_INT, "42804", ["x = <NULL>, y = <NULL>"]),
           (MIXED, "00000", ["x = <NULL>, y = <NULL>", "x = 2, y = <NULL>", "x = 3, y = 4"]),
           (GRID, "00000", ["x = 1, y = 2", "x = <NULL>, y = <NULL>", "x = 2, y = <NULL>", "x = 3, y = 4"])],
    4058: [(PAIR_NULL, "22004", []), (PAIR_EMPTY, "2202E", []),
           (MIXED, "00000", ['{NULL,"(2,)","(3,4)"}']),
           (GRID, "00000", ['[3:4]={"(1,2)",NULL}', '[3:4]={"(2,)","(3,4)"}'])],
}


def forms():
    sources = {line: sql for _, line, sql in statements(SOURCE.read_text())}
    assert PINS.keys() == CASES.keys() == TARGETS.keys()
    for line, pins in PINS.items():
        sql = sources[line]
        pair = (sql, canonical(sql))
        assert tuple(hashlib.sha256(s.encode()).hexdigest() for s in pair) == pins
        yield line, pair


def probe(pg, sql, literal, code, notices):
    # A fresh backend per call is necessary for the first-use record plan.
    cmd = f"BEGIN; {sql.rstrip(';')}; SET LOCAL transaction_read_only=on; SELECT foreach_test({literal}); ROLLBACK;"
    proc = subprocess.run([*pg, "-XAtq", "-v", "ON_ERROR_STOP=1", "-v", "VERBOSITY=verbose"],
                          input=cmd, text=True, capture_output=True, timeout=30)
    actual = re.findall(r"(?m)^NOTICE:  00000: (.*)$", proc.stderr)
    errors = re.findall(r"(?m)^ERROR:  ([0-9A-Z]{5}):", proc.stderr)
    assert errors == ([] if code == "00000" else [code]), (cmd, proc.stderr)
    assert (proc.returncode == 0) == (code == "00000") and actual == notices, (cmd, proc.stderr)


def scenarios(line, info):
    integer = {"tables": [], "routineInvocationTypes": ["integer[]"]}
    composite = {"tables": [], "plpgsqlArrayInvocation": info}
    yield {"tables": []}, ("rejection" if line == 3979 else "open"), None
    if line == 4029:
        yield integer, "record", None
        yield composite, "record", None
    for (literal, value), state, notices in CASES[line]:
        schema = dict(composite if "xy_tuple" in literal else integer, plpgsqlForeachArray=value)
        yield schema, "actual", (literal, state, notices)
    args = dict(composite if line == 4058 else integer)
    for actual in [array([1], [2]), array([], [0]), array([None], [1], [2147483647]),
                   array([None], [1] * 7), array(["1"])]:
        yield dict(args, plpgsqlForeachArray=actual), "guard", None
    yield dict(args, routineInvocationNulls=[True], plpgsqlForeachArray=EMPTY[1]), "guard", None
    if line in (4029, 4043, 4058):
        bad = dict(info, arrayElementOid=0)
        yield dict(composite, plpgsqlArrayInvocation=bad, plpgsqlForeachArray=ROWS[1]), "guard", None
    if line == 4058:
        yield dict(composite, plpgsqlArrayInvocation=dict(info, name="other"),
                   plpgsqlForeachArray=ROWS[1]), "guard", None


def check(path, line, sql, schema, mode, expected):
    from check_plpgsql_creation_actions_cli import check_registration
    path.write_text(json.dumps(schema))
    extra = ["--schema", str(path)]
    target, width = TARGETS[line]
    for level in ("contract", "checked"):
        run = invoke(["--assurance", level, *extra], stdin=sql)
        out = json.loads(run.stdout)
        assert run.returncode == EXIT_CODES[out["status"]], (sql, out)
        creation = out.pop("creationAssurance")
        assert out["stage"] == "plpgsql-body" and creation["stage"] == "plpgsql-creation"
        check_registration(EXE, schema, sql, creation)
        if mode == "actual":
            _, code, notices = expected
            value = schema["plpgsqlForeachArray"]
            rank = None if value is None else len(value["dimensions"])
            assert out["foreachInvocation"] == dict(target=target, slice=width, notices=notices,
                                                     inputRank=rank, sqlstate=code), (line, schema, out)
            assert out["externalConditions"]
            if code == "00000":
                assert out["status"] == ("valid" if level == "contract" else "checked")
            else:
                assert out["status"] == ("invalid" if level == "contract" else "rejected")
                assert out["diagnostic"]["code"] == "postgresql." + code
        elif mode == "rejection":
            assert out["status"] == ("invalid" if level == "contract" else "rejected")
            assert out["diagnostic"]["code"] == "plpgsql_foreach_rejection" and out["externalConditions"]
            assert "staticContract" not in out and "foreachInvocation" not in out
            assert out["foreachRejection"] == dict(target=target, slice=width, scope="every-array",
                stage="function-invocation", iterations=0, notices=[], possibleSqlstates=["22004", "2202E", "42804"])
        else:
            from plpgsql_body_context import stock_obligation
            site = "compilation" if line == 4058 else "call"
            pending = stock_obligation(sql, out, site) if mode == "open" else out
            assert pending["status"] == "unsupported" and "foreachInvocation" not in out
            reason = {"open": "routine_plpgsql_arguments", "record": "plpgsql_foreach_record",
                      "guard": "plpgsql_foreach_value"}[mode]
            assert pending["diagnostic"]["code"] == reason, (line, schema, out)
            if mode == "open":
                proof = out["staticContract"]
                assert (proof["kind"], proof["target"], proof["slice"]) == ("foreach-array", target, width)
                assert proof["stage"] == "function-invocation" and proof["invocation"] == "unresolved"
                assert proof["conditions"] and proof["obligations"]
            else:
                assert "staticContract" not in out
        if level == "contract":
            body, registration = out, creation
    run = invoke(["--postgres-typed", *extra], stdin=sql)
    assert run.returncode == 0
    item, = json.loads(run.stdout)["statements"]
    assert item["static"] == {**registration, "bodyAssurance": body}, (line, item["static"], body)
    return body


def exercise(pg, path):
    assert native(pg, "SHOW server_version_num") == "160015"
    native(pg, "CREATE TYPE xy_tuple AS (x integer,y integer)")
    info = json.loads(native(pg, DESCRIPTOR))
    total = guards = 0
    for line, pair in forms():
        for schema, mode, case in scenarios(line, info):
            reports = []
            for sql in pair:
                reports.append(check(path, line, sql, schema, mode, case))
                if mode == "actual":
                    probe(pg, sql, *case)
                    total += 1
                else:
                    guards += 1
            assert reports[0] == reports[1], (line, schema)
    return total, guards


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--local-bin", required=True)
    args = parser.parse_args()
    with connection(args) as pg, TemporaryDirectory() as directory:
        total, guards = exercise(pg, Path(directory) / "schema.json")
    print(f"Checked seven FOREACH functions in both forms, {total} first calls and {guards} declaration-only or malformed snapshots.")


if __name__ == "__main__":
    main()
