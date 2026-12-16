#!/usr/bin/env python3
"""Compare typed PL/pgSQL calls to a private PostgreSQL 16.15 instance.

Registration is observed independently from invocation. The executable
body check uses positional, already evaluated values. SQL call text is
generated only from the pinned small integer, Boolean and array vectors.
"""
import argparse
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from check_assurance_cli import EXE
from check_initial_definitions_cli import typed as supplied
from check_initial_pl_entry_flow_cli import CASES as ROUTES
from check_initial_routine_options_cli import assurance, fingerprint, typed
from check_plpgsql_query_cli import function
from check_postgresql_cli import connection
from check_postgresql_grammar_cli import require
from check_procedure_call_cli import native

REVIEWED = "3b5c23cd1e9ecd99f43360874d4233fa3ade82282131aa175cbdd267e2c351e3"



def scalar(statements, args="x int", decl=""):
    return function(args, "int", decl + "BEGIN " + statements + " END")


FLOW = {rule: source for rule, _, _, _, source in ROUTES}
# Declaration, argument types, public rule, expected (inputs, result or SQLSTATE).
# A returned NULL is distinct from a missing RETURN.
PROGRAMS = [
    (FLOW["if-guard"], ["int"], "if",
     [([0], "2F005"), ([1], 1), ([-2147483648], "2F005"), ([None], "2F005")]),
    (FLOW["while-guard"], ["int"], "while",
     [([None], "2F005"), ([0], "2F005"), ([2147483647], 7)]),
    (FLOW["integer-range"], ["int"], "integer-range",
     [([0], "2F005"), ([8], 1), ([2147483647], 1), ([None], "22004")]),
    (FLOW["foreach"], ["int[]"], "foreach",
     [([[]], "2F005"), ([[1, 2]], 1), ([[None, 2]], None), ([None], "22004"), ([[-9]], -9)]),
    ("CREATE FUNCTION public.pick(x int) RETURNS int LANGUAGE plpgsql AS $$BEGIN CASE x WHEN 1,2 THEN "
     "RETURN 17; WHEN 4 THEN RETURN 33; ELSE END CASE; END$$", ["int"], "case",
     [([1], 17), ([2], 17), ([4], 33), ([9], "2F005"), ([None], "2F005")]),
    (scalar("CASE WHEN x>3 THEN RETURN 5; ELSE END CASE;"), ["int"], "case",
     [([None], "2F005"), ([2], "2F005"), ([4], 5)]),
    (scalar("CASE x WHEN 7 THEN NULL; END CASE;"), ["int"], "case",
     [([None], "20000"), ([1], "20000"), ([7], "2F005")]),
    (scalar("IF x < 1 THEN RETURN $1; ELSIF x = 1 THEN RETURN 3; END IF;"), ["int"], "if",
     [([-7], -7), ([1], 3), ([2], "2F005"), ([None], "2F005")]),
    (scalar("IF f.x > 1 THEN RETURN f.x; END IF;"), ["int"], "if",
     [([1], "2F005"), ([8], 8)]),
    (scalar("IF $1 THEN RETURN 9; END IF;", "boolean"), ["boolean"], "if",
     [([False], "2F005"), ([True], 9), ([None], "2F005")]),
    (scalar("IF array_length($1,1)>1 THEN RETURN $1[1]; END IF;", "int[]"), ["int[]"], "if",
     [([None], "2F005"), ([[]], "2F005"), ([[9]], "2F005"), ([[8, 2]], 8), ([[None, 8]], None)]),
    (scalar("IF array_length($1,1) IS NULL THEN RETURN 3; END IF;", "int[]"), ["int[]"], "if",
     [([None], 3), ([[]], 3), ([[1]], "2F005")]),
    (scalar("IF cardinality($1)=0 THEN RETURN 2; END IF;", "int[]"), ["int[]"], "if",
     [([None], "2F005"), ([[]], 2), ([[None]], "2F005")]),
    (scalar("<<walk>> WHILE $1>4 LOOP RETURN $1; END LOOP;"), ["int"], "while",
     [([9], 9), ([4], "2F005"), ([None], "2F005")]),
    (scalar("<<b>> LOOP EXIT b WHEN $1 IS NULL; IF x>0 THEN RETURN x; END IF; EXIT; END LOOP;"),
     ["int"], "loop", [([None], "2F005"), ([3], 3), ([-1], "2F005")]),
    (scalar("<<walk>> FOR i IN REVERSE x..-4 BY 2 LOOP CONTINUE walk WHEN i>0; RETURN walk.i; END LOOP;"),
     ["int"], "integer-range", [([5], -1), ([6], 0), ([-5], "2F005"), ([None], "22004")]),
    (scalar("FOR i IN x..y BY k LOOP RETURN i; END LOOP;", "x int,y int,k int"),
     ["int", "int", "int"], "integer-range",
     [([1, 2, 1], 1), ([3, 2, 1], "2F005"), ([1, 2, None], "22004"),
      ([3, 2, 0], "22023"), ([0, 1, -2], "22023"), ([None, 1, 0], "22004")]),
    (scalar("<<walk>> FOREACH v IN ARRAY $1 LOOP CONTINUE walk WHEN v IS NULL; RETURN v; END LOOP;",
            "int[]", "DECLARE v int; "), ["int[]"], "foreach",
     [([None], "22004"), ([[]], "2F005"), ([[None]], "2F005"), ([[None, -7]], -7)]),
    (scalar("<<outer_loop>> FOR i IN 1..x LOOP LOOP EXIT outer_loop WHEN i=1; EXIT; END LOOP; "
            "RETURN 9; END LOOP;"), ["int"], "integer-range",
     [([0], "2F005"), ([2], "2F005"), ([None], "22004")]),
    (scalar("IF FOUND THEN RETURN 3; END IF;", "", "DECLARE found boolean := true; "),
     [], "local-found", [([], 3)]),
    (scalar("PERFORM 1; IF FOUND THEN RETURN 3; END IF;", "", "DECLARE x int; "),
     [], "perform-found", [([], 3)]),
    (scalar("FOR x IN x..2 LOOP RETURN x; END LOOP;"), ["int"], "integer-range",
     [([1], 1), ([3], "2F005"), ([None], "22004")]),
    (scalar("FOR x IN 1..2 LOOP RETURN f.x; END LOOP;"), ["int"], "integer-range",
     [([3], 3), ([None], None)]),
    (scalar("FOR x IN 1..2 LOOP RETURN $1; END LOOP;"), ["int"], "integer-range",
     [([3], 3), ([None], None)]),
    (scalar("<<outer_loop>> FOR x IN 1..2 LOOP RETURN outer_loop.x; END LOOP;"), ["int"], "integer-range",
     [([3], 1), ([None], 1)]),
    (scalar("IF x>1 THEN RETURN 7; ELSIF x>0 THEN RETURN -x; END IF;"), ["int"], "if",
     [([2], 7), ([1], -1), ([None], "2F005")]),
    (scalar("WHILE x>1 LOOP EXIT; END LOOP; IF x=0 THEN RETURN 9; END IF;"), ["int"], "while",
     [([0], 9), ([1], "2F005"), ([2], "2F005")]),
]


def forms(binary):
    rows = []
    for source, types, rule, vectors in PROGRAMS:
        src = typed(binary, source)
        rendered = src["canonical"]
        again = typed(binary, rendered)
        require(src["ast"] == again["ast"] and rendered == again["canonical"], source)
        rows.append((source, rendered, types, rule, vectors))
    return rows


def value(arg, kind):
    if arg is None:
        return "NULL::" + kind
    if kind == "int[]":
        require(type(arg) is list, arg)
        return "ARRAY[" + ",".join(value(x, "int") for x in arg) + "]::int[]"
    if kind == "boolean":
        require(type(arg) is bool, arg)
        return "TRUE" if arg else "FALSE"
    require(kind == "int" and type(arg) is int and -(2**31) <= arg < 2**31, arg)
    return f"({arg})::int"


def observe(pg, src, sql, types, inputs, expected):
    name = "pick" if "public.pick" in src else "f"
    require(len(types) == len(inputs), inputs)
    args = ", ".join(value(arg, kind) for kind, arg in zip(types, inputs))
    call = "BEGIN;" + sql + "; SELECT coalesce(public." + name + "(" + args + ")::text,'<null>');ROLLBACK"
    if isinstance(expected, str):
        native(pg, call, expected)
    else:
        outcome = native(pg, call)
        require(outcome == ("<null>" if expected is None else str(expected)), (sql, inputs, outcome, expected))


def snapshot(path, values, **metadata):
    path.write_text(json.dumps({"tables": [], "routineInvocationArguments": values, **metadata}))


def verify(binary, path, sql, rule, inputs, expected, compared):
    snapshot(path, inputs)
    static = supplied(binary, sql, path)[0]
    require(static["status"] == "unsupported" and static["stage"] == "plpgsql-creation", static)
    for r, accepted, failed in [(static["bodyAssurance"], "valid", "invalid"),
                                (assurance(binary, sql, "contract", path), "valid", "invalid"),
                                (assurance(binary, sql, "checked", path), "checked", "rejected")]:
        require(r.get("controlStage") == "function-invocation" and r.get("stage") == "plpgsql-body"
                and r.get("externalConditions"), (sql, inputs, r))
        if "creationAssurance" in r:
            require(r["creationAssurance"]["status"] == "unsupported", r)
        outcome = r["invocationFlow"]
        require(outcome["arguments"] == inputs and outcome["rule"] == rule
                and outcome["entryFlowCompared"] is compared, (sql, inputs, outcome))
        if isinstance(expected, str):
            require(r["status"] == failed and outcome.get("sqlstate") == expected and
                    outcome["outcome"] == ("fallthrough" if expected == "2F005" else "error") and
                    r["diagnostic"]["code"] == "postgresql." + expected, (sql, inputs, r))
        else:
            require(r["status"] == accepted and "catalogUnchanged" not in r and
                    outcome["outcome"] == "returned" and outcome["value"] == expected, (sql, inputs, r))


def guard_cases(binary, path):
    # The unchanged body judgment carries no claim about malformed snapshots.
    for source, inputs in [
        (FLOW["if-guard"], []), (FLOW["if-guard"], [1, 2]), (FLOW["if-guard"], "1"),
        (FLOW["if-guard"], [True]), (FLOW["if-guard"], [1.5]), (FLOW["if-guard"], ["1"]),
        (FLOW["if-guard"], [-2147483649]), (FLOW["if-guard"], [2147483648]),
        (FLOW["foreach"], [1]), (FLOW["foreach"], [["1"]]), (FLOW["foreach"], [[[1]]]),
        (FLOW["foreach"], [[None, 2147483648]]),
        (scalar("IF x>0 THEN RETURN x+1; END IF;"), [2147483647]),
        (scalar("IF x>0 THEN RETURN CAST(x AS bigint); END IF;"), [1]),
        (scalar("<<cycle>> WHILE x>0 LOOP CONTINUE cycle; END LOOP;"), [1]),
        (scalar("FOR i IN 1..x LOOP CONTINUE; END LOOP;"), [2147483647]),
    ]:
        snapshot(path, inputs)
        r = assurance(binary, source, "contract", path)
        require(r["status"] == "unsupported" and "invocationFlow" not in r, (source, inputs, r))
    for rule in ("if-guard", "while-guard", "integer-range", "foreach"):
        path.write_text('{"tables":[]}')
        r = assurance(binary, FLOW[rule], "contract", path)
        require(r["status"] == "unsupported" and r["diagnostic"]["code"] == "routine_plpgsql_fallthrough"
                and "invocationFlow" not in r, r)
    snapshot(path, [[None]], routineInvocationNulls=[False])
    r = assurance(binary, FLOW["foreach"], "contract", path)
    require(r["status"] == "valid" and r["invocationFlow"]["value"] is None, r)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--local-bin", required=True)
    args = parser.parse_args()
    rows = forms(args.binary)
    require(fingerprint(rows) == REVIEWED, "unreviewed routine source, rendering or arguments")
    with TemporaryDirectory() as folder, connection(args) as pg:
        require(native(pg, "SHOW server_version_num") == "160015", "expected PostgreSQL 16.15")
        path = Path(folder) / "arguments.json"
        for i, (src, canonical, types, rule, vectors) in enumerate(rows):
            for sql in (src, canonical):
                native(pg, "BEGIN;" + sql + ";ROLLBACK")
                for inputs, expected in vectors:
                    verify(args.binary, path, sql, rule, inputs, expected, i < 4)
                    observe(pg, src, sql, types, inputs, expected)
        guard_cases(args.binary, path)
    print(f"Verified {len(rows)} PL/pgSQL source/rendering pairs with {sum(len(r[-1]) for r in rows)} "
          "argument vectors and independent registration checks on PostgreSQL 16.15")


if __name__ == "__main__":
    main()
