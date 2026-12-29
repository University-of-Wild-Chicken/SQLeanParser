#!/usr/bin/env python3
"""Check unmarked routine identities without registered OUT positions."""
import argparse
from collections import Counter
from pathlib import Path
from tempfile import TemporaryDirectory

from check_assurance_cli import EXE
from check_postgresql_grammar_cli import require
from check_routine_lookup_cli import ARRAY, CREATE, FUNCTION, INPUT, base, compare, fixture, links

SCALAR_ARRAY = "CREATE PROCEDURE witness_1(a integer, b integer[]) LANGUAGE SQL AS 'SELECT 1';"
INTERLEAVED = ("CREATE PROCEDURE witness_1(x int, OUT z int, y int[]) "
               "LANGUAGE SQL AS 'SELECT 42';")
RETURN_ONLY = "CREATE FUNCTION witness_1(OUT x int) LANGUAGE SQL AS 'SELECT 42';"
AGG = "CREATE AGGREGATE witness_1(*) (SFUNC=pg_catalog.int8inc, STYPE=bigint, INITCOND='0');"
CASES = {
    "scalar": (INPUT, ["int", "integer[]", "integer ARRAY[3]", "SETOF integer"]),
    "array": (ARRAY, ["int", "integer[]", "integer ARRAY[3]", "SETOF integer"]),
    "two": (SCALAR_ARRAY, ["int", "int[]", "int, int[]", "int[], int", "int, int", "int[], int[], int"]),
    "interleaved": (INTERLEAVED, ["int", "int[]", "int, int[]", "int[], int", "int, int", "int[], int[], int"]),
    "overloads": (INPUT + ARRAY, ["int", "int[]", "SETOF int", "integer ARRAY[1]"]),
    "function": (FUNCTION, ["int", "int[]", "SETOF int", "integer ARRAY[1]"]),
    "output-function": (RETURN_ONLY, ["int", "int[]"]),
    "aggregate": (AGG, ["int", "int[]", "int, int[]"]),
    "occupied": (ARRAY + ARRAY.replace("PROCEDURE ", "PROCEDURE witness_1."), ["int", "int[]"]),
    "member": (INPUT + "ALTER EXTENSION witness_1 ADD PROCEDURE witness_1(IN int)", ["int", "int[]"]),
}


def commands(label, args):
    for sig in args:
        kinds = ["PROCEDURE"] if label == "output-function" else ["PROCEDURE", "ROUTINE"]
        for kind in kinds:
            target = f"{kind} witness_1({sig})"
            yield f"COMMENT ON {target} IS 'matched'"
            yield f"ALTER {target} SET SCHEMA witness_1"
            for op in ("ADD", "DROP"):
                yield f"ALTER EXTENSION witness_1 {op} {target}"


def replay(db, args, path, label, signatures, results):
    schemas, queries = fixture.catalog(db)
    sql = list(commands(label, signatures))
    for membership in [False, True]:
        ctx = dict(tables=[], objectOwners=schemas["objectOwners"])
        if membership:
            ctx["objectDependencies"] = links.dependencies(schemas["catalogObjects"])
        texts = [s for s in sql if s.startswith("ALTER EXTENSION") == membership]
        for i, (q, c, row) in enumerate(links.paired(args, path, ctx, texts)):
            case = q, c, label
            code = compare(db, queries, schemas, case, row)
            status = "unsupported" if args.baseline else ("valid" if code == "00000" else "invalid")
            require(row["status"] == status, (case, status, code, row))
            if not args.baseline and i == 0:
                base.checked_report(args.binary, path, c, row)
            results.append((*case, code))
    if label in ("two", "interleaved"):
        # The input OIDs form a proper subsequence. The omitted OUT argument changes the answer.
        q = "COMMENT ON PROCEDURE witness_1(int, int, int[]) IS NULL"
        ctx = dict(tables=[], objectOwners=schemas["objectOwners"])
        (q, c, row), = links.paired(args, path, ctx, [q])
        code = compare(db, queries, schemas, (q, c, label), row)
        require(row["status"] == "unsupported" and code == ("00000" if label == "interleaved" else "42883"),
                (label, q, code, row))


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--local-bin", type=Path, required=True)
    parser.add_argument("--baseline", action="store_true")
    args = parser.parse_args()
    results = []
    with TemporaryDirectory() as tmp, fixture.local(args.local_bin) as db:
        path = Path(tmp) / "catalog.json"
        for label, (setup, signatures) in CASES.items():
            with db.transaction(force_rollback=True):
                db.execute(CREATE + setup)
                replay(db, args, path, label, signatures, results)
    counts = dict(sorted(Counter(r[-1] for r in results).items()))
    require(len(results) == 288 and counts == {"00000": 76, "42723": 2, "42809": 8, "42883": 176, "55000": 26}
            and base.digest(results) == "646cc29f6866f53d36eb1551f742148eb04b8199155b9428dbaf630a4c6f16a1",
            ("signature replay changed", counts, base.digest(results)))
    print("Routine argument order", len(results), counts, base.digest(results))


if __name__ == "__main__":
    main()
