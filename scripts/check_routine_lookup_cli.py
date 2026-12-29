#!/usr/bin/env python3
"""Routine lookup on closed input signatures with proallargtypes omitted."""
import argparse
from collections import Counter
from pathlib import Path
from tempfile import TemporaryDirectory

import check_object_dependencies_cli as links
import check_object_prerequisites_cli as fixture
from check_assurance_cli import EXE
from check_partial_moves_cli import native
from check_postgresql_grammar_cli import require
from check_schema_relocation_cli import transition

base = fixture.base
CREATE = "CREATE SCHEMA witness_1; CREATE EXTENSION witness_1;"
INPUT = "CREATE PROCEDURE witness_1(IN x integer) LANGUAGE SQL AS 'SELECT 42';"
OUTPUT = "CREATE PROCEDURE witness_1(OUT x integer) LANGUAGE SQL AS 'SELECT 42';"
ARRAY = "CREATE PROCEDURE witness_1(IN x integer[]) LANGUAGE SQL AS 'SELECT 42';"
FUNCTION = "CREATE FUNCTION witness_1(integer) RETURNS integer LANGUAGE SQL RETURN 1;"
CASES = {
    "absent": "",
    "function": FUNCTION,
    "input": INPUT,
    "output": OUTPUT,
    "ambiguous": INPUT + OUTPUT,
    "array": ARRAY,
    "member": INPUT + "ALTER EXTENSION witness_1 ADD PROCEDURE witness_1(IN integer);",
    "denied": INPUT + "CREATE ROLE reader; GRANT USAGE, CREATE ON SCHEMA witness_1 TO reader; SET LOCAL ROLE reader;",
    "occupied": INPUT + INPUT.replace("PROCEDURE ", "PROCEDURE witness_1."),
}


def commands(label):
    args = ["IN integer", "IN integer[]", "OUT integer", "INOUT integer", "x IN integer, OUT y integer", "missing"]
    if label == "absent":
        args += ["integer", "SETOF integer", "integer ARRAY[1]"]
    for kind in ("PROCEDURE", "ROUTINE"):
        for sig in args:
            target = f"{kind} witness_1({sig})"
            yield f"COMMENT ON {target} IS 'new'"
            yield f"ALTER {target} SET SCHEMA witness_1"
            if label != "denied":
                for verb in ("ADD", "DROP"):
                    yield f"ALTER EXTENSION witness_1 {verb} {target}"


def compare(db, queries, schemas, case, row):
    q, c, _ = case
    if " SET SCHEMA " in q:
        code = native(db, q)
        require(code == native(db, c), case)
        if row["status"] == "valid":
            require(code == "00000" and row["externalConditions"] and row["outputColumns"] == [], case)
            for sql in (q, c):
                transition(db, sql, schemas, row)
        elif row["status"] == "invalid":
            require(code != "00000" and row["diagnostic"]["code"] == "postgresql." + code
                    and row["refutation"].startswith("schema-move-") and "namespaceChange" not in row, (case, code, row))
    else:
        observation = base.observe(db, queries, q)
        code = observation[0]
        require(observation == base.observe(db, queries, c), case)
        if row["status"] != "unsupported":
            links.compare(row, observation, schemas["catalogObjects"], (0, q, case[-1]))
    return code


def replay(args, path, db, label, results):
    schemas, queries = fixture.catalog(db)
    state = schemas["catalogObjects"]
    for members in (False, True):
        sql = [q for q in commands(label) if q.startswith("ALTER EXTENSION") == members]
        if not sql:
            continue
        ctx = dict(tables=[], objectOwners=schemas["objectOwners"])
        if members:
            ctx["objectDependencies"] = links.dependencies(state)
        for i, (q, c, row) in enumerate(links.paired(args, path, ctx, sql)):
            case = q, c, label
            code = compare(db, queries, schemas, case, row)
            expected = "unsupported" if args.baseline else ("valid" if code == "00000" else "invalid")
            require(row["status"] == expected, (case, code, row))
            if not args.baseline and i in (0, len(sql)-1):
                for text in (q, c):
                    base.checked_report(args.binary, path, text, row)
            results.append((label, q, c, code))


def controls(args, path, db, label):
    schemas, queries = fixture.catalog(db)
    ctx = dict(tables=[], objectOwners=schemas["objectOwners"])
    hidden = [f"COMMENT ON {k} witness_1(integer) IS NULL" for k in ("PROCEDURE", "ROUTINE")]
    hidden += [f"ALTER {k} witness_1(integer) SET SCHEMA witness_1" for k in ("PROCEDURE", "ROUTINE")]
    for q, c, doc in links.paired(args, path, ctx, hidden):
        expected = "42725" if label == "ambiguous" else "00000"
        require(native(db, q) == native(db, c) == expected, (label, q, c))
        if label == "input" and not args.baseline:
            require(doc["status"] == "valid", (label, q, doc))
            compare(db, queries, schemas, (q, c, label), doc)
        else:
            require(doc["status"] == "unsupported" and not any(k in doc for k in
                    ("address", "namespaceChange", "refutation", "commentAddress")), (label, q, doc))
    owners = ctx["objectOwners"]
    for cat, name in [("pg_proc", "witness_1"), ("pg_type", "int4")]:
        opened = dict(owners, closedNames=[k for k in owners["closedNames"] if k != [cat, name]])
        sql = [q.replace("(integer)", "(IN integer)") for q in hidden]
        for q, _, doc in links.paired(args, path, dict(ctx, objectOwners=opened), sql):
            require(doc["status"] == "unsupported", (label, cat, q, doc))


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--local-bin", type=Path, required=True)
    parser.add_argument("--baseline", action="store_true")
    args = parser.parse_args()
    results = []
    with TemporaryDirectory() as tmp, fixture.local(args.local_bin) as db:
        path = Path(tmp) / "state.json"
        for label, sql in CASES.items():
            with db.transaction(force_rollback=True):
                db.execute(CREATE + sql)
                replay(args, path, db, label, results)
                if label in ("input", "output", "ambiguous"):
                    controls(args, path, db, label)
    counts = dict(sorted(Counter(r[-1] for r in results).items()))
    require(len(results) == 432 and counts == {
        "00000": 93, "42501": 12, "42704": 68, "42723": 6, "42809": 12, "42883": 208, "55000": 33,
    } and base.digest(results) == "fd44621a37a06d998497e1355a0299c91be0ce7dc00d40fcfe364ec9f9353716",
            ("routine references", counts, base.digest(results)))
    print("Routine references", len(results), counts, base.digest(results))


if __name__ == "__main__":
    main()
