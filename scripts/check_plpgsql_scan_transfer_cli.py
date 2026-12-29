#!/usr/bin/env python3
"""Compare PG16.15 relation scans, variable conflicts and SELECT INTO transfers."""
import argparse
from collections import Counter
from itertools import product
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from check_assurance_cli import EXE
from check_initial_database_transitions_cli import local_cluster
from check_plpgsql_row_calls_cli import FUNCTIONS
from check_plpgsql_row_entry_cli import TARGETS, sources
from check_polymorphic_obligations_cli import typed
from check_polymorphic_source_calls import digest, encoded
from check_postgresql_grammar_cli import require
from check_sql_polymorphic_families_cli import assurance


PAIRS = "0b9faa50f6d5ab6f7c5630d6c7d4b51383a4c1733d4c5fae88a068177545ea32"
NATIVE = "f286b8098b81dc49fe3a8cc4d0713c428de60672d3ea67457de5dfa5a78a4e50"
EXPECTED = {("select-into", "00000"): 48, ("select-into", "42703"): 4, ("select-into", "42883"): 40,
            ("table-scan", "00000"): 156, ("variable-conflict", "00000"): 112,
            ("variable-conflict", "42702"): 137, ("variable-conflict", "42703"): 10,
            ("variable-conflict", "42804"): 194}
SCANS = [576, 1490, 1502, 3054]
CONFLICTS = [3881, 3893, 3906]
TYPES = ["smallint", "integer", "bigint", "text", "boolean", "varchar(3)", "integer[]", "text[]"]
ARRAYS = ["smallint", "integer", "bigint", "text", "boolean", "varchar(3)"]
VALUES = {"smallint": [-32768, 32767], "integer": [2**31 - 1, -(2**31)], "bigint": [2**63 - 1, -(2**63)],
          "text": ["🦕", "two"], "boolean": [False, True], "varchar(3)": ["é好𐌀", "x"], "char(3)": ["a  ", "é好𐌀"]}


def value(t, i):
    if t.endswith("[]"):
        return [VALUES[t[:-2]][i], None]
    return VALUES[t][i]


def conflicts():
    for a, b in product(TYPES, repeat=2):
        for names in [("q1", "q2"), ("q2", "q1")]:
            if names == ("q1", "q2") and a == b == "bigint":
                continue
            cols = list(zip(names, [a, b]))
            yield cols, [[value(a, 0), value(b, 1)], [None, value(b, 0)], [value(a, 1), None]], []
    for layout in [
        [("q1", "smallint"), ("q2", "bigint")], [("q2", "text"), ("q1", "integer")],
        [("q2", "text")], [("q1", "integer")], [("other", "text")],
        [("a", "bigint"), ("q2", "text")], [("a", "integer"), ("q2", "integer")],
        [("q2", "bigint"), ("a", "bigint")], [("q2", "integer"), ("a", "text")],
        [("q1", "bigint"), ("q2", "bigint"), ("z", "text")],
        [("q2", "integer"), ("x", "boolean"), ("q1", "bigint")],
        [("x", "boolean"), ("z", "bigint"), ("q2", "smallint")],
    ]:
        yield layout, [], []
        yield layout, [[value(t, 0) for _, t in layout]], []


def scans():
    for t in ARRAYS:
        matrix = [value(t, 0), None, value(t, 1)]
        for rank in range(1, 7):
            if rank > 1:
                matrix = [matrix]
            yield [("id", "integer"), ("payload", t + "[]")], [[1, matrix], [2, []], [3, None]], []
    for t in ["smallint", "varchar(3)", "char(3)"]:
        yield [("payload", t)], [[value(t, 0)], [None], [value(t, 1)]], []


def into():
    for key, data in product(["smallint", "integer", "bigint"], ["text[]", "bigint[]", "char(3)", "varchar(3)"]):
        layout = [("value", data), ("rngfuncid", key)]
        rows = [[value(data, 0), None], [value(data, 1), 1], [None, 1], [value(data, 0), 2]]
        for actual in [1, 2, 3, None]:
            yield layout, rows, [actual]
    for t in ["boolean", "text", "char(3)", "varchar(3)"] + [name + "[]" for name in ARRAYS]:
        for actual in [None, 1]:
            yield [("rngfuncid", t)], [[value(t, 0)]], [actual]
            yield [("rngfuncid", t)], [], [actual]
    for actual in [None, 1]:
        yield [("other", "integer")], [[1]], [actual]
        yield [("other", "integer")], [], [actual]


def entries(binary):
    for key, forms in sources(binary).items():
        n = key[1]
        if n not in SCANS + CONFLICTS + [185]:
            continue
        table = TARGETS[key][0]
        operation, cases = (("variable-conflict", conflicts()) if n in CONFLICTS else
                            ("table-scan", scans()) if n in SCANS else ("select-into", into()))
        for layout, rows, params in cases:
            desc = dict(name=table, schema="public", exposeUnqualified=True,
                        columns=[dict(name=name, type=ty) for name, ty in layout])
            env = dict(tables=[desc], plpgsqlRowSource=dict(scans=[rows] * (2 if n == 3054 else 1)))
            if params:
                env.update(routineInvocationArguments=params, routineInvocationNulls=[x is None for x in params])
            yield n, forms, operation, env


def observe(db, n, form, env):
    """Only pinned definitions, table names, columns and type spellings reach PostgreSQL."""
    import psycopg
    desc, = env["tables"]
    name, cols = desc["name"], desc["columns"]
    args = env.get("routineInvocationArguments", [])
    sql = f"SELECT * FROM {FUNCTIONS[n]}(" + ",".join(["%s::integer"] * len(args)) + ")"
    with db.transaction(force_rollback=True):
        fields = ", ".join(c["name"] + " " + c["type"] for c in cols)
        db.execute(f"CREATE TABLE {name}(retired integer, {fields})")
        db.execute(f"ALTER TABLE {name} DROP COLUMN retired")
        bind = ", ".join("%s::" + c["type"] for c in cols)
        for row in env["plpgsqlRowSource"]["scans"][0]:
            db.execute(f"INSERT INTO {name} VALUES ({bind})", row)
        seen = [list(row) for row in db.execute(f"SELECT * FROM {name}").fetchall()]
        require(all(encoded(rows) == encoded(seen) for rows in env["plpgsqlRowSource"]["scans"]), (env, seen))
        db.execute(form, prepare=False)
        try:
            data = [list(row) for row in db.execute(sql, args or None, prepare=False).fetchall()]
        except psycopg.Error as err:
            require(err.sqlstate in {"42702", "42703", "42804", "42883"}, (err, sql, env))
            return dict(sqlstate=err.sqlstate)
        return dict(sqlstate="00000", rows=data)


def want(operation, env, native):
    desc, = env["tables"]
    return dict(operation=operation, type=desc["name"], columns=[c["name"] for c in desc["columns"]], **native)


def check(args, path, forms, env, expected):
    docs = [assurance(args.binary, form, tier, path) for form in forms for tier in ("contract", "checked")]
    context = (forms[1], env, expected, docs[0])
    require(all(d["stage"] == "plpgsql-body" and d["creationAssurance"]["status"] == "unsupported"
                for d in docs), context)
    if args.baseline or expected is None:
        require(all(d["status"] == "unsupported" and "rowInvocation" not in d
                    and d["diagnostic"]["code"] == "plpgsql_row_input" for d in docs), context)
        return
    state = expected["sqlstate"]
    require(all(encoded(d["rowInvocation"]) == encoded(expected) and d["externalConditions"] for d in docs), context)
    if state == "00000":
        require([d["status"] for d in docs] == ["valid", "checked"] * 2, context)
        require([d["evidence"] for d in docs] == ["declarative-derivation", "checker-acceptance"] * 2, context)
    else:
        require([d["status"] for d in docs] == ["invalid", "rejected"] * 2 and
                all(d["diagnostic"]["code"] == "postgresql." + state for d in docs), context)
    if state in ("42703", "42804") or expected["operation"] == "select-into":
        for form, doc in zip(forms, docs[::2], strict=True):
            body = typed(args.binary, form, path)["static"]["bodyAssurance"]
            require(encoded(body) == encoded({k: v for k, v in doc.items() if k != "creationAssurance"}), context)


def boundaries(args, path, forms):
    bad = [
        ("integer[]", [[1], [2, 3]]), ("integer[]", [[1], None]), ("integer[]", [[]]),
        ("integer[]", [[[[[[[1]]]]]]]), ("integer[]", [False]), ("integer[]", 1),
        ("smallint[]", [32768]), ("smallint", -32769), ("bigint[]", [2**63]),
        ("boolean[]", [1]), ("varchar(3)", "𐌀abc"), ("char(3)", "a"),
        ("text[]", ["bad\0input"]), ("integer", 2147483648),
    ]
    for t, value in bad:
        desc = dict(name="found_test_tbl", schema="public", exposeUnqualified=True,
                    columns=[dict(name="a", type=t)])
        env = dict(tables=[desc], plpgsqlRowSource=dict(scans=[[[value]]]))
        path.write_text(json.dumps(env))
        check(args, path, forms, env, None)
    for src in [dict(scans=[]), dict(scans=[[[1, 2]]]), dict(scans=[[], []]), dict(scans=[[]], extra=1)]:
        env = dict(tables=[desc], plpgsqlRowSource=src)
        path.write_text(json.dumps(env))
        check(args, path, forms, env, None)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--binary", type=Path, default=EXE)
    p.add_argument("--local-bin", type=Path, required=True)
    p.add_argument("--baseline", action="store_true")
    args = p.parse_args()
    pairs, results, counts, seen = [], [], Counter(), set()
    with TemporaryDirectory() as temp, local_cluster(args.local_bin) as db:
        path = Path(temp) / "input.json"
        for n, forms, operation, env in entries(args.binary):
            if n == 1490 and n not in seen:
                boundaries(args, path, forms)
            seen.add(n)
            path.write_text(json.dumps(env))
            left, right = [observe(db, n, form, env) for form in forms]
            require(encoded(left) == encoded(right), (n, env, left, right))
            pairs.append((forms[1], env))
            results.append(left)
            check(args, path, forms, env, want(operation, env, left))
            counts[operation, left["sqlstate"]] += 1
    require(seen == set(SCANS + CONFLICTS + [185]) and len(pairs) == len(set(map(encoded, pairs))) == 701
            and digest(encoded(pairs)) == PAIRS, "changed row inputs or declaration selection")
    require(counts == EXPECTED and digest(encoded(results)) == NATIVE, counts)
    print("PL/pgSQL scan transfers", len(pairs), dict(sorted(counts.items())), digest(encoded(pairs)),
          digest(encoded(results)))


if __name__ == "__main__":
    main()
