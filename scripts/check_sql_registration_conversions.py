#!/usr/bin/env python3
"""Compare SQL routine creation when analysis coerces an unknown string."""
import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from check_assurance_cli import EXE
from check_plpgsql_source_bodies import checked_statement
from check_sql_source_bodies import creation_states, replay


# The dead branch and the unused COALESCE argument are still type-checked at
# creation. No call of the created function is needed to see these errors.
EXPRESSIONS = [
    ("int", "COALESCE(1, 'abc')", "COALESCE(1, 2)"),
    ("int", "CASE WHEN TRUE THEN 1 ELSE 'abc' END", "CASE WHEN TRUE THEN 1 ELSE 2 END"),
    ("int", "CASE WHEN 'abc' THEN 1 ELSE 2 END", "CASE WHEN FALSE THEN 1 ELSE 2 END"),
    ("int", "LEAST(1, 'abc')", "LEAST(1, 2)"),
    ("int", "GREATEST(1, 'abc')", "GREATEST(1, 2)"),
    ("int", "NULLIF(1, 'abc')", "NULLIF(1, 2)"),
    ("int[]", "ARRAY[1, 'abc']", "ARRAY[1, 2]"),
    ("int[]", "ARRAY[1, 2] || 'x'", "ARRAY[1, 2] || ARRAY[3]"),
    # Predicate operands must pass their selected input function. Keep the
    # positive controls uncast so that they exercise the same contextual rule.
    ("bool", "ARRAY[1] @> 'x'", "ARRAY[1] @> '{1}'"),
    ("bool", "'x' <@ ARRAY[1]", "'{1}' <@ ARRAY[1]"),
    ("bool", "ARRAY[1] && 'x'", "ARRAY[1] && '{2}'"),
    ("bool", "'{}'::jsonb @> 'x'", "'{}'::jsonb @> '{}'"),
    ("bool", "'x' <@ '{}'::jsonb", "'{}' <@ '{}'::jsonb"),
    ("text", "'{}'::jsonb #>> 'x'", "'{}'::jsonb #>> '{x}'"),
    ("bool", "'{}'::jsonb ?& 'x'", "'{}'::jsonb ?& '{x}'"),
    ("bool", "ROW(1) = ROW('x')", "ROW(1) = ROW('2')"),
    ("bool", "ROW(1, 2) < ROW('x', 2)", "ROW(1, 2) < ROW('3', 2)"),
    ("bool", "ROW(1, 'x') IS DISTINCT FROM ROW(2, 3)", "ROW(1, '2') IS DISTINCT FROM ROW(2, 3)"),
    ("bool", "'x' IN (SELECT 1)", "'1' IN (SELECT 1)"),
    ("bool", "'x' = ANY(SELECT 1)", "'1' = ANY(SELECT 1)"),
    ("bool", "'x' < ALL(SELECT 1)", "'2' < ALL(SELECT 1)"),
    ("bool", "ROW('x', 2) = ANY(SELECT 1, 2)", "ROW('1', 2) = ANY(SELECT 1, 2)"),
    ("bool", "ROW(1, 'x') IN (SELECT 1, 2)", "ROW(1, '2') IN (SELECT 1, 2)"),
]
BODIES = ["RETURN {}", "AS $$SELECT {}$$", "BEGIN ATOMIC SELECT {}; END"]
NAME = "sqlean_conversions"


def cases():
    for ty, bad, good in EXPRESSIONS:
        for body in BODIES:
            for expr, expected in [(bad, "22P02"), (good, "00000")]:
                yield f"CREATE FUNCTION {NAME}() RETURNS {ty} LANGUAGE SQL {body.format(expr)}", expected


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--local-bin", type=Path, required=True)
    args = parser.parse_args()
    binary = args.binary.resolve()
    sqls, expected = map(list, zip(*cases(), strict=True))

    def canonical(sql):
        result, text = replay(binary, ("conversion", 1, 1, sql))
        assert result["body"] == "typed" and text, (sql, result)
        return text

    with TemporaryDirectory() as directory, ThreadPoolExecutor(4) as pool:
        declarations = sqls + list(pool.map(canonical, sqls))
        states, rows, catalog = creation_states(args, declarations, [NAME])
        path = Path(directory) / "catalog.json"
        path.write_text(json.dumps(catalog))

        def inspect(sql):
            return checked_statement(binary, path, sql)["static"]

        results = list(pool.map(inspect, declarations))

    errors = []
    for sql, wanted, state, row, result in zip(declarations, expected * 2, states, rows, results, strict=True):
        assert state == wanted, (sql, state, wanted)
        assert result["stage"] == "sql-creation" and result["bodyAssurance"]["stage"] == "sql-body", (sql, result)
        if wanted == "00000":
            matched = result["status"] == "valid" and result.get("outputRoutine") == row
        else:
            matched = (result["status"] == "invalid" and result["diagnostic"]["code"] == "postgresql." + wanted
                       and result["bodyAssurance"]["status"] != "valid")
        if not matched:
            errors.append((sql, state, result["status"], result.get("diagnostic")))
    assert not errors, (len(errors), errors[:10])
    print(f"SQL registration conversions matched {len(sqls)} source and {len(sqls)} canonical declarations: "
          f"{dict(Counter(states))}")


if __name__ == "__main__":
    main()
