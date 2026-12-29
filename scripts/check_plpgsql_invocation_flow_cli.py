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

REVIEWED = "da3543eda766f4a3dd7ba1e196dd7d732abafca7cc0d106d7db3d022411e98a9"


def scalar(statements, args="x int", decl=""):
    return function(args, "int", decl + "BEGIN " + statements + " END")


FLOW = {rule: source for rule, _, _, _, source in ROUTES}


def truth_table(rows):
    # Rows and columns are FALSE, TRUE, NULL. A missing return distinguishes
    # FALSE from SQL NULL in each of these three-way branches.
    values = (False, True, None)
    return [([x, y], rows[i][j]) for i, x in enumerate(values) for j, y in enumerate(values)]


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
    # Arithmetic is checked only on a reached path. An overflow in a
    # nested expression can precede a mathematically representable result.
    (scalar("IF x>0 THEN RETURN x+1; END IF;"), ["int"], "if",
     [([2147483647], "22003"), ([2147483646], 2147483647), ([None], "2F005"), ([0], "2F005")]),
    (scalar("IF x<0 THEN RETURN x-1; END IF;"), ["int"], "if",
     [([-2147483648], "22003"), ([-2147483647], -2147483648), ([None], "2F005")]),
    (scalar("IF x IS NOT NULL THEN RETURN x*2; END IF;"), ["int"], "if",
     [([1073741824], "22003"), ([1073741823], 2147483646), ([-1073741825], "22003"),
      ([-1073741824], -2147483648), ([0], 0)]),
    (scalar("IF x IS NOT NULL THEN RETURN -x; END IF;"), ["int"], "if",
     [([-2147483648], "22003"), ([-2147483647], 2147483647), ([2147483647], -2147483647)]),
    (scalar("IF x IS NULL THEN RETURN x+1; END IF;"), ["int"], "if",
     [([None], None), ([2147483647], "2F005")]),
    (scalar("IF x>0 THEN RETURN y+x; END IF;", "x int,y int"), ["int", "int"], "if",
     [([2147483647, None], None), ([2147483647, 0], 2147483647), ([2147483647, 1], "22003")]),
    (scalar("IF x>0 THEN RETURN (x+1)-1; END IF;"), ["int"], "if",
     [([2147483647], "22003"), ([2147483646], 2147483646)]),
    (scalar("IF x+1>0 THEN RETURN x; END IF;"), ["int"], "if",
     [([2147483647], "22003"), ([2147483646], 2147483646), ([None], "2F005")]),
    (scalar("IF x>0 THEN RETURN 1; ELSIF -x>0 THEN RETURN 2; END IF;"), ["int"], "if",
     [([-2147483648], "22003"), ([2147483647], 1), ([-1], 2), ([0], "2F005")]),
    (scalar("WHILE x>0 LOOP RETURN 1+x; END LOOP;"), ["int"], "while",
     [([2147483647], "22003"), ([2147483646], 2147483647), ([0], "2F005")]),
    (scalar("FOR i IN x..x LOOP RETURN i+1; END LOOP;"), ["int"], "integer-range",
     [([2147483647], "22003"), ([2147483646], 2147483647), ([None], "22004")]),
    (scalar("WHILE x+1>0 LOOP RETURN x; END LOOP;"), ["int"], "while",
     [([2147483647], "22003"), ([2147483646], 2147483646), ([-1], "2F005"), ([None], "2F005")]),
    (scalar("LOOP EXIT WHEN 0 < x+1; RETURN x; END LOOP;"), ["int"], "loop",
     [([2147483647], "22003"), ([0], "2F005"), ([-1], -1), ([None], None)]),
    (scalar("IF x>0 THEN RETURN 1+(x+1); END IF;"), ["int"], "if",
     [([2147483647], "22003"), ([2147483646], "22003"), ([2147483645], 2147483647)]),
    (scalar("IF x>0 THEN RETURN -(x+1); END IF;"), ["int"], "if",
     [([2147483647], "22003"), ([2147483646], -2147483647)]),
    (scalar("IF x=2147483647 THEN RETURN x; ELSIF x+1>0 THEN RETURN x; END IF;"), ["int"], "if",
     [([2147483647], 2147483647), ([2147483646], 2147483646), ([-1], "2F005")]),
    (scalar("IF x>0 THEN RETURN 2147483647+1; END IF;"), ["int"], "if",
     [([1], "22003"), ([-1], "2F005"), ([None], "2F005")]),
    (scalar("FOR i IN 1..1 LOOP CONTINUE WHEN x+1>0; RETURN i; END LOOP;"), ["int"], "integer-range",
     [([2147483647], "22003"), ([0], "2F005"), ([-1], 1), ([None], 1)]),
    (scalar("IF x>0 THEN RETURN (x+1)*0; END IF;"), ["int"], "if",
     [([2147483647], "22003"), ([1], 0), ([None], "2F005")]),
    (scalar("IF x>0 THEN RETURN 0*(x+1); END IF;"), ["int"], "if",
     [([2147483647], "22003"), ([1], 0), ([None], "2F005")]),
    (scalar("IF x IS NULL THEN RETURN x*0; END IF;"), ["int"], "if",
     [([None], None), ([0], "2F005")]),
    # PostgreSQL int4 division truncates toward zero. The sign of a
    # nonzero remainder follows the dividend. NULL skips the operator.
    (scalar("IF take_it THEN RETURN x/y; END IF;", "x int,y int,take_it boolean"),
     ["int", "int", "boolean"], "if",
     [([7, 3, True], 2), ([-7, 3, True], -2), ([7, -3, True], -2), ([-7, -3, True], 2),
      ([-1, 2, True], 0), ([-2147483648, 1, True], -2147483648), ([-2147483648, -1, True], "22003"),
      ([-2147483648, -2147483648, True], 1), ([2147483647, -2147483648, True], 0),
      ([0, 0, True], "22012"), ([None, 0, True], None), ([1, None, True], None),
      ([-2147483648, -1, False], "2F005"), ([1, 0, None], "2F005")]),
    (scalar("IF take_it THEN RETURN x%y; END IF;", "x int,y int,take_it boolean"),
     ["int", "int", "boolean"], "if",
     [([7, 3, True], 1), ([-7, 3, True], -1), ([7, -3, True], 1), ([-7, -3, True], -1),
      ([-1, 2, True], -1), ([-2147483648, -1, True], 0), ([-2147483648, -3, True], -2),
      ([-2147483648, -2147483648, True], 0), ([2147483647, -2147483648, True], 2147483647),
      ([0, 0, True], "22012"), ([None, 0, True], None), ([1, None, True], None),
      ([1, 0, False], "2F005")]),
    (scalar("IF x>0 THEN RETURN x/0; END IF;"), ["int"], "if",
     [([1], "22012"), ([0], "2F005"), ([None], "2F005")]),
    (scalar("IF x>0 THEN RETURN x%0; END IF;"), ["int"], "if",
     [([1], "22012"), ([0], "2F005"), ([None], "2F005")]),
    (scalar("IF x<0 THEN RETURN x/(-1); END IF;"), ["int"], "if",
     [([-2147483648], "22003"), ([-2147483647], 2147483647), ([1], "2F005")]),
    (scalar("IF x<0 THEN RETURN x%(-1); END IF;"), ["int"], "if",
     [([-2147483648], 0), ([-2147483647], 0), ([1], "2F005")]),
    (scalar("IF x<0 THEN RETURN -(x/0); END IF;"), ["int"], "if",
     [([-1], "22012"), ([0], "2F005")]),
    (scalar("IF x IS NOT NULL THEN RETURN 0*(10/x); END IF;"), ["int"], "if",
     [([0], "22012"), ([-3], 0), ([None], "2F005")]),
    (scalar("IF x IS NOT NULL THEN RETURN (10%x)+1; END IF;"), ["int"], "if",
     [([0], "22012"), ([-3], 2), ([None], "2F005")]),
    (scalar("IF x IS NOT NULL THEN RETURN x/(x%2); END IF;"), ["int"], "if",
     [([2], "22012"), ([-3], 3), ([None], "2F005")]),
    (scalar("IF x IS NOT NULL THEN RETURN (x+1)/2; END IF;"), ["int"], "if",
     [([2147483647], "22003"), ([2147483646], 1073741823), ([None], "2F005")]),
    (scalar("IF x IS NOT NULL THEN RETURN 1%(x+1); END IF;"), ["int"], "if",
     [([2147483647], "22003"), ([-1], "22012"), ([2], 1), ([None], "2F005")]),
    (scalar("IF 5/x>0 THEN RETURN x; END IF;"), ["int"], "if",
     [([0], "22012"), ([2], 2), ([-2], "2F005"), ([None], "2F005")]),
    (scalar("IF x>0 THEN RETURN x; ELSIF 0<5%x THEN RETURN 2; END IF;"), ["int"], "if",
     [([0], "22012"), ([1], 1), ([-2], 2), ([None], "2F005")]),
    (scalar("WHILE x/(-1)>0 LOOP RETURN x; END LOOP;"), ["int"], "while",
     [([-2147483648], "22003"), ([-2], -2), ([0], "2F005"), ([None], "2F005")]),
    (scalar("WHILE 0<5/x LOOP RETURN x; END LOOP;"), ["int"], "while",
     [([0], "22012"), ([2], 2), ([-2], "2F005"), ([None], "2F005")]),
    (scalar("LOOP EXIT WHEN 0<5%x; RETURN x; END LOOP;"), ["int"], "loop",
     [([0], "22012"), ([2], "2F005"), ([1], 1), ([None], None)]),
    (scalar("FOR i IN 1..1 LOOP CONTINUE WHEN 5/x>0; RETURN i; END LOOP;"), ["int"], "integer-range",
     [([0], "22012"), ([1], "2F005"), ([-2], 1), ([None], 1)]),
    (scalar("FOR i IN 10/x..9 LOOP RETURN i; END LOOP;"), ["int"], "integer-range",
     [([0], "22012"), ([-3], -3), ([1], "2F005"), ([None], "22004")]),
    (scalar("FOR i IN x..(5%x) LOOP RETURN i; END LOOP;"), ["int"], "integer-range",
     [([0], "22012"), ([-3], -3), ([1], "2F005"), ([None], "22004")]),
    (scalar("FOR i IN 1..4 BY 10/x LOOP RETURN i; END LOOP;"), ["int"], "integer-range",
     [([0], "22012"), ([3], 1), ([-3], "22023"), ([23], "22023"), ([None], "22004")]),
    (scalar("FOR i IN 1..x+1 BY 1/0 LOOP RETURN i; END LOOP;"), ["int"], "integer-range",
     [([2147483647], "22003"), ([2], "22012"), ([-2], "22012"), ([None], "22004")]),
    (scalar("IF NOT (1/x>0) THEN RETURN x; END IF;"), ["int"], "if",
     [([0], "22012"), ([1], "2F005"), ([-2], -2), ([None], "2F005")]),
    (scalar("IF 1%x IS NULL THEN RETURN x; END IF;"), ["int"], "if",
     [([0], "22012"), ([1], "2F005"), ([None], None)]),
    (scalar("IF x/(-1) IS NOT NULL THEN RETURN x; END IF;"), ["int"], "if",
     [([-2147483648], "22003"), ([1], 1), ([None], "2F005")]),
    # A CASE evaluates the subject first, then only as many WHEN arms
    # as needed. The first branch protects later, invalid expressions.
    (scalar("CASE 5/x WHEN 1 THEN RETURN x; ELSE END CASE;"), ["int"], "case",
     [([0], "22012"), ([3], 3), ([2], "2F005"), ([None], "2F005")]),
    (scalar("CASE x/(-1) WHEN 1 THEN RETURN x; ELSE END CASE;"), ["int"], "case",
     [([-2147483648], "22003"), ([-1], -1), ([2], "2F005"), ([None], "2F005")]),
    (scalar("CASE WHEN x>0 THEN RETURN x; WHEN 1/x>0 THEN RETURN 2; ELSE END CASE;"), ["int"], "case",
     [([0], "22012"), ([1], 1), ([-1], "2F005"), ([None], "2F005")]),
    (scalar("CASE WHEN x=0 THEN RETURN 3; WHEN 1%x=0 THEN RETURN x; ELSE END CASE;"), ["int"], "case",
     [([0], 3), ([1], 1), ([-2], "2F005"), ([None], "2F005")]),
    (scalar("CASE 1 WHEN x THEN RETURN x; WHEN 3/x THEN RETURN 7; ELSE END CASE;"), ["int"], "case",
     [([0], "22012"), ([1], 1), ([2], 7), ([None], "2F005")]),
    (scalar("CASE 0 WHEN x THEN RETURN 4; WHEN 1%x THEN RETURN 7; ELSE END CASE;"), ["int"], "case",
     [([0], 4), ([1], 7), ([2], "2F005"), ([None], "2F005")]),
    (scalar("CASE WHEN 1/x>0 THEN NULL; END CASE;"), ["int"], "case",
     [([0], "22012"), ([1], "2F005"), ([-1], "20000"), ([None], "20000")]),
    # A named argument and its positional and function-qualified aliases
    # designate the same mutable slot for the duration of a call.
    (scalar("x:=x+1; IF x>0 THEN RETURN $1; END IF;"), ["int"], "scalar",
     [([0], 1), ([4], 5), ([-1], "2F005"), ([None], "2F005"), ([2147483647], "22003")]),
    (scalar("x:=x+y; IF x IS NOT NULL THEN RETURN f.x+$2; END IF;", "x int,y int"),
     ["int", "int"], "scalar",
     [([1, 2], 5), ([-2, 3], 4), ([2, None], "2F005"), ([None, 2], "2F005"),
      ([2147483646, 1], "22003"), ([2147483647, 1], "22003")]),
    (scalar("x:=NULL; IF $1 IS NULL THEN RETURN x; END IF;"), ["int"], "scalar",
     [([1], None), ([None], None)]),
    (scalar("IF x>0 THEN x:=x*3; ELSE x:=-x; END IF; IF x<12 THEN RETURN x; END IF;"),
     ["int"], "if", [([1], 3), ([4], "2F005"), ([-1], 1), ([None], "2F005"),
                     ([2147483647], "22003"), ([-2147483648], "22003")]),
    (scalar("IF x IS NULL THEN RETURN 7; END IF; x:=9/x; IF x>0 THEN RETURN x; END IF;"),
     ["int"], "if", [([0], "22012"), ([1], 9), ([4], 2), ([-4], "2F005"), ([None], 7)]),
    (scalar("CASE x WHEN 0 THEN x:=1; WHEN 1 THEN x:=2; ELSE x:=-1; END CASE; "
            "IF x>0 THEN RETURN $1; END IF;"), ["int"], "case",
     [([0], 1), ([1], 2), ([2], "2F005"), ([None], "2F005")]),
    (scalar("CASE WHEN x<=0 THEN x:=9/x; WHEN x=1 THEN x:=9; END CASE; IF x>0 THEN RETURN x; END IF;"),
     ["int"], "case", [([0], "22012"), ([-1], "2F005"), ([1], 9), ([2], "20000"), ([None], "20000")]),
    # Local declaration order, null defaults, and errors raised before
    # the first executable statement or on a reached assignment.
    (scalar("IF n>0 THEN RETURN n; END IF;", decl="DECLARE n int:=x; "),
     ["int"], "local-integer", [([0], "2F005"), ([4], 4), ([-3], "2F005"), ([None], "2F005")]),
    (scalar("IF n IS NULL THEN RETURN n; END IF;", decl="DECLARE n int; "),
     ["int"], "local-integer", [([4], None), ([None], None)]),
    (scalar("IF q IS NOT NULL THEN RETURN q; END IF;", decl="DECLARE n int:=x+1; q int:=10/n; "),
     ["int"], "local-integer", [([0], 10), ([1], 5), ([-1], "22012"), ([-3], -5),
                               ([2147483647], "22003"), ([None], "2F005")]),
    (scalar("n:=x+1; IF n>0 THEN RETURN n; END IF;", decl="DECLARE n int; "),
     ["int"], "local-integer", [([0], 1), ([-1], "2F005"), ([2147483647], "22003"), ([None], "2F005")]),
    (scalar("IF x>0 THEN n:=x; END IF; IF n IS NOT NULL THEN RETURN n; END IF;",
            decl="DECLARE n int; "), ["int"], "local-integer",
     [([None], "2F005"), ([-1], "2F005"), ([1], 1)]),
    (scalar("BEGIN DECLARE b int:=x+1; BEGIN n:=b*2; END; END; IF n>0 THEN RETURN n; END IF;",
            decl="DECLARE n int; "), ["int"], "local-integer",
     [([None], "2F005"), ([-1], "2F005"), ([1], 4), ([2147483647], "22003")]),
    # Re-evaluate a WHILE test in the updated scope, preserve writes across
    # transfers, and do not execute the remainder of the body after EXIT.
    (scalar("WHILE x>0 LOOP x:=x-1; IF x=3 THEN RETURN x; END IF; END LOOP;"),
     ["int"], "while", [([5], 3), ([3], "2F005"), ([None], "2F005"), ([0], "2F005")]),
    (scalar("WHILE x>0 LOOP n:=n+x; x:=x-1; END LOOP; IF n>0 THEN RETURN n; END IF;",
            decl="DECLARE n int:=0; "), ["int"], "local-integer",
     [([0], "2F005"), ([4], 10), ([10], 55), ([None], "2F005"), ([2147483647], "22003")]),
    (scalar("WHILE 4/x>0 LOOP x:=x-1; END LOOP; IF x<0 THEN RETURN x; END IF;"),
     ["int"], "while", [([3], "22012"), ([0], "22012"), ([5], "2F005"), ([-2], -2), ([None], "2F005")]),
    (scalar("LOOP EXIT WHEN x IS NULL; EXIT WHEN x<=0; x:=x-1; CONTINUE WHEN x=2; "
            "IF x=1 THEN RETURN $1; END IF; END LOOP;"), ["int"], "loop",
     [([3], 1), ([2], 1), ([1], "2F005"), ([None], "2F005")]),
    (scalar("<<walk>> LOOP EXIT walk WHEN x IS NULL; EXIT walk WHEN x<=0; "
            "x:=x-1; CONTINUE walk; x:=1/0; END LOOP; IF x=0 THEN RETURN x; END IF;"),
     ["int"], "loop", [([2], 0), ([0], 0), ([-1], "2F005"), ([None], "2F005")]),
    # Range bounds are frozen on entry. The loop's integer variable
    # shadows its outer namesake and is discarded when the loop exits.
    (scalar("FOR i IN 1..x LOOP n:=n+i; END LOOP; IF n>0 THEN RETURN n; END IF;",
            decl="DECLARE n int:=0; "), ["int"], "local-integer",
     [([0], "2F005"), ([1], 1), ([5], 15), ([None], "22004")]),
    (scalar("FOR i IN 1..x LOOP x:=x+1; END LOOP; IF x>0 THEN RETURN x; END IF;"),
     ["int"], "integer-range", [([0], "2F005"), ([4], 8), ([2147483647], "22003"), ([None], "22004")]),
    (scalar("FOR i IN 1..x LOOP i:=i+10; n:=n+i; END LOOP; IF n>0 THEN RETURN n; END IF;",
            decl="DECLARE n int:=0; "), ["int"], "local-integer",
     [([0], "2F005"), ([3], 36), ([None], "22004")]),
    (scalar("FOR x IN 1..x LOOP x:=x+1; END LOOP; IF x>0 THEN RETURN $1; END IF;"),
     ["int"], "integer-range", [([0], "2F005"), ([3], 3), ([None], "22004")]),
    (scalar("<<walk>> FOR i IN REVERSE x..1 BY 2 LOOP CONTINUE walk WHEN i=3; "
            "n:=n+walk.i; END LOOP; IF n>0 THEN RETURN n; END IF;", decl="DECLARE n int:=0; "),
     ["int"], "local-integer", [([0], "2F005"), ([5], 6), ([4], 6), ([None], "22004")]),
    (scalar("FOR i IN 1..x LOOP EXIT WHEN i=3; n:=n+i; END LOOP; IF n>0 THEN RETURN n; END IF;",
            decl="DECLARE n int:=0; "), ["int"], "local-integer",
     [([1], 1), ([3], 3), ([9], 3), ([0], "2F005"), ([None], "22004")]),
    (scalar("<<walk>> FOR i IN 1..x LOOP FOR j IN 1..3 LOOP CONTINUE walk WHEN j=2; "
            "n:=n+i; END LOOP; n:=1/0; END LOOP; IF n>0 THEN RETURN n; END IF;",
            decl="DECLARE n int:=0; "), ["int"], "local-integer",
     [([0], "2F005"), ([1], 1), ([4], 10), ([None], "22004")]),
    (scalar("<<walk>> FOR i IN 1..x LOOP FOR j IN 1..3 LOOP EXIT walk WHEN j=2; "
            "n:=n+i; END LOOP; n:=1/0; END LOOP; IF n>0 THEN RETURN n; END IF;",
            decl="DECLARE n int:=0; "), ["int"], "local-integer",
     [([0], "2F005"), ([1], 1), ([4], 1), ([None], "22004")]),
    (scalar("FOR i IN 1..x LOOP n:=n+i; END LOOP; IF i>0 THEN RETURN n+i; END IF;",
            decl="DECLARE i int:=10; n int:=0; "), ["int"], "local-integer",
     [([0], 10), ([4], 20), ([None], "22004")]),
    # FOREACH writes the declared target, unlike a FOR index.
    (scalar("FOREACH n IN ARRAY $1 LOOP NULL; END LOOP; IF n IS NOT NULL THEN RETURN n; END IF;",
            "int[]", "DECLARE n int:=7; "), ["int[]"], "foreach",
     [([[]], 7), ([[1, 2]], 2), ([[None]], "2F005"), ([[None, -2]], -2), ([None], "22004")]),
    (scalar("FOREACH i IN ARRAY $1 LOOP CONTINUE WHEN i IS NULL; n:=n+i; END LOOP; "
            "IF n>0 THEN RETURN n; END IF;", "int[]", "DECLARE i int; n int:=0; "),
     ["int[]"], "foreach", [([[]], "2F005"), ([[1, None, 2]], 3), ([[None]], "2F005"),
                          ([[2147483647, 1]], "22003"), ([None], "22004")]),
    (scalar("FOREACH n IN ARRAY $1 LOOP n:=n*2; EXIT WHEN n>3; END LOOP; "
            "IF n IS NOT NULL THEN RETURN n; END IF;", "int[]", "DECLARE n int; "),
     ["int[]"], "foreach", [([[]], "2F005"), ([[1, 2, 3]], 4), ([[None]], "2F005"),
                          ([[1, 2147483647]], "22003"), ([None], "22004")]),
    # FOUND is initialized false and updated when a FOR or FOREACH exits.
    (scalar("FOR i IN 1..x LOOP NULL; END LOOP; IF FOUND THEN RETURN 5; END IF;"),
     ["int"], "integer-range", [([0], "2F005"), ([2], 5), ([None], "22004")]),
    (scalar("FOR i IN 1..x LOOP EXIT; END LOOP; IF FOUND THEN RETURN 8; END IF;"),
     ["int"], "integer-range", [([0], "2F005"), ([2], 8), ([None], "22004")]),
    (scalar("IF FOUND THEN RETURN 1; END IF; FOR i IN 1..x LOOP IF FOUND THEN RETURN 2; END IF; "
            "END LOOP; IF FOUND THEN RETURN 3; END IF;"), ["int"], "if",
     [([0], "2F005"), ([1], 3), ([2], 3), ([None], "22004")]),
    (scalar("FOR i IN 1..1 LOOP NULL; END LOOP; FOR j IN 1..x LOOP NULL; END LOOP; "
            "IF NOT FOUND THEN RETURN 5; END IF;"), ["int"], "integer-range",
     [([0], 5), ([1], "2F005"), ([None], "22004")]),
    (scalar("FOREACH n IN ARRAY $1 LOOP NULL; END LOOP; IF FOUND THEN RETURN n; END IF;",
            "int[]", "DECLARE n int; "), ["int[]"], "foreach",
     [([[]], "2F005"), ([[1, 2]], 2), ([[None]], None), ([None], "22004")]),
    # Explicit [] asks for a zero-argument invocation. Omitting the
    # invocation leaves the judgment about the declaration unchanged.
    (scalar("IF x>0 THEN RETURN x; END IF;", "", "DECLARE x int:=5; "),
     [], "local-integer", [([], 5)]),
    (scalar("FOR i IN 1..3 LOOP n:=n+i; END LOOP; IF n>0 THEN RETURN n; END IF;",
            "", "DECLARE n int:=0; "), [], "local-integer", [([], 6)]),
    (scalar("WHILE n<10 LOOP n:=n+2; END LOOP; IF n>0 THEN RETURN n; END IF;",
            "", "DECLARE n int:=1; "), [], "local-integer", [([], 11)]),
    (scalar("IF x>0 THEN RETURN x; END IF;", "", "DECLARE x int:=1/0; "),
     [], "local-integer", [([], "22012")]),
    (scalar("IF x>0 THEN RETURN x; END IF;", "", "DECLARE x int:=2147483647+1; "),
     [], "local-integer", [([], "22003")]),
    (scalar("IF x>0 THEN RETURN x; END IF;", "", "DECLARE x int; "),
     [], "local-integer", [([], "2F005")]),
    (scalar("FOR i IN 1..3 LOOP NULL; END LOOP; IF FOUND THEN RETURN 3; END IF;", ""),
     [], "integer-range", [([], 3)]),
    # Each element updates an argument in place. The snapshot reports
    # the original inputs, even when the returning expression sees a write.
    (scalar("FOREACH x IN ARRAY a LOOP NULL; END LOOP; IF x IS NOT NULL THEN RETURN $1; END IF;",
            "x int,a int[]"), ["int", "int[]"], "scalar",
     [([1, []], 1), ([None, []], "2F005"), ([2, [3, 4]], 4), ([3, [None]], "2F005"), ([4, None], "22004")]),
    (scalar("FOR i IN 1..x LOOP x:=x-i; IF x<=0 THEN EXIT; END IF; END LOOP; "
            "IF x IS NOT NULL THEN RETURN x; END IF;"), ["int"], "integer-range",
     [([0], 0), ([5], -1), ([7], -3), ([None], "22004")]),
    (scalar("FOR i IN 1..x BY k LOOP k:=k+1; END LOOP; IF k>0 THEN RETURN k; END IF;",
            "x int,k int"), ["int", "int"], "integer-range",
     [([5, 1], 6), ([5, 2], 5), ([0, 1], 1), ([2, 0], "22023"),
      ([2, None], "22004"), ([1, 2147483647], "22003")]),
    # Boolean writes, including positional and qualified reads of the same slot.
    (scalar("x:=NOT x; IF x THEN RETURN 3; END IF;", "x boolean"), ["boolean"], "scalar",
     [([False], 3), ([True], "2F005"), ([None], "2F005")]),
    (scalar("x:=NOT x; IF $1 IS NULL THEN RETURN 2; ELSIF f.x THEN RETURN 1; END IF;", "x boolean"),
     ["boolean"], "scalar", [([False], 1), ([True], "2F005"), ([None], 2)]),
    (scalar("y:=x OR y; IF f.y IS NULL THEN RETURN 2; ELSIF $2 THEN RETURN 1; END IF;",
            "x boolean,y boolean"), ["boolean", "boolean"], "scalar",
     truth_table([["2F005", 1, 2], [1, 1, 1], [2, 1, 2]])),
    (scalar("x:=x AND y; IF $1 IS NULL THEN RETURN 2; ELSIF f.x THEN RETURN 1; END IF;",
            "x boolean,y boolean"), ["boolean", "boolean"], "scalar",
     truth_table([["2F005"] * 3, ["2F005", 1, 2], ["2F005", 2, 2]])),
    (scalar("IF (x = y) IS NULL THEN RETURN 2; ELSIF x = y THEN RETURN 1; END IF;",
            "x boolean,y boolean"), ["boolean", "boolean"], "if",
     truth_table([[1, "2F005", 2], ["2F005", 1, 2], [2, 2, 2]])),
    (scalar("IF (x <> y) IS NULL THEN RETURN 2; ELSIF x <> y THEN RETURN 1; END IF;",
            "x boolean,y boolean"), ["boolean", "boolean"], "if",
     truth_table([["2F005", 1, 2], [1, "2F005", 2], [2, 2, 2]])),
    (scalar("IF (x < y) IS NULL THEN RETURN 2; ELSIF x < y THEN RETURN 1; END IF;",
            "x boolean,y boolean"), ["boolean", "boolean"], "if",
     truth_table([["2F005", 1, 2], ["2F005", "2F005", 2], [2, 2, 2]])),
    (scalar("IF (x >= y) IS NULL THEN RETURN 2; ELSIF x >= y THEN RETURN 1; END IF;",
            "x boolean,y boolean"), ["boolean", "boolean"], "if",
     truth_table([[1, "2F005", 2], [1, 1, 2], [2, 2, 2]])),
    (scalar("IF NOT (x AND y) THEN RETURN 1; ELSIF (x AND y) IS NULL THEN RETURN 2; END IF;",
            "x boolean,y boolean"), ["boolean", "boolean"], "if",
     truth_table([[1, 1, 1], [1, "2F005", 2], [1, 2, 2]])),
    (scalar("IF NOT (x OR y) THEN RETURN 1; ELSIF (x OR y) IS NULL THEN RETURN 2; END IF;",
            "x boolean,y boolean"), ["boolean", "boolean"], "if",
     truth_table([[1, "2F005", 2], ["2F005"] * 3, [2, "2F005", 2]])),
    (scalar("CASE x WHEN y THEN RETURN 1; WHEN TRUE THEN RETURN 2; ELSE END CASE;",
            "x boolean,y boolean"), ["boolean", "boolean"], "case",
     truth_table([[1, "2F005", "2F005"], [2, 1, 2], ["2F005"] * 3])),
    (scalar("CASE x WHEN y,TRUE THEN RETURN 1; WHEN FALSE THEN NULL; END CASE;", "x boolean,y boolean"),
     ["boolean", "boolean"], "case", truth_table([[1, "2F005", "2F005"], [1] * 3, ["20000"] * 3])),
    (scalar("CASE WHEN x AND y THEN RETURN 1; WHEN x OR y THEN RETURN 2; ELSE END CASE;",
            "x boolean,y boolean"), ["boolean", "boolean"], "case",
     truth_table([["2F005", 2, "2F005"], [2, 1, 2], ["2F005", 2, "2F005"]])),
    (scalar("CASE WHEN x IS NULL OR x=0 THEN RETURN 4; WHEN 5/x>0 THEN RETURN 1; WHEN x=-3 THEN NULL; END CASE;"),
     ["int"], "case", [([None], 4), ([0], 4), ([2], 1), ([-1], "20000"), ([-3], "2F005")]),
    (scalar("CASE WHEN x IS NULL OR x=1 THEN RETURN 4; WHEN 5/x>0 THEN RETURN 1; ELSE END CASE;"),
     ["int"], "case", [([None], 4), ([0], "22012"), ([1], 4), ([2], 1), ([-1], "2F005")]),
    # Lexical initializers run in order and freeze only the declared constant.
    (scalar("IF n>0 THEN RETURN x; END IF;", decl="DECLARE n CONSTANT int:=x; "),
     ["int"], "local-integer", [([1], 1), ([0], "2F005"), ([None], "2F005")]),
    (scalar("x:=x+1; IF x>0 THEN RETURN n; END IF;", decl="DECLARE n CONSTANT int:=x; "),
     ["int"], "local-integer", [([1], 1), ([0], 0), ([-1], "2F005"), ([2147483647], "22003")]),
    (scalar("IF b THEN RETURN 1; ELSIF b IS NULL THEN RETURN 2; END IF;",
            "x boolean", "DECLARE b boolean:=NOT x; "), ["boolean"], "local-boolean",
     [([False], 1), ([True], "2F005"), ([None], 2)]),
    (scalar("IF b IS NULL THEN b:=x>0; END IF; IF b THEN RETURN x; END IF;",
            decl="DECLARE b boolean; "), ["int"], "local-boolean",
     [([1], 1), ([-1], "2F005"), ([None], "2F005")]),
    (scalar("x:=NOT x; IF b THEN RETURN 1; ELSIF x THEN RETURN 2; END IF;",
            "x boolean", "DECLARE b CONSTANT boolean:=x; "), ["boolean"], "local-boolean",
     [([True], 1), ([False], 2), ([None], "2F005")]),
    (scalar("IF b THEN RETURN n; END IF;", decl="DECLARE n CONSTANT int:=5/x; b boolean:=n>0; "),
     ["int"], "local-integer", [([0], "22012"), ([2], 2), ([6], "2F005"), ([None], "2F005")]),
    (scalar("IF b THEN RETURN n; END IF;", decl="DECLARE b boolean:=x>0; n int:=x+1; "),
     ["int"], "local-boolean", [([0], "2F005"), ([2], 3), ([2147483647], "22003")]),
    (scalar("b:=1/x>0; IF b THEN RETURN 4; END IF;", decl="DECLARE b boolean:=false; "),
     ["int"], "local-boolean", [([0], "22012"), ([1], 4), ([2], "2F005"), ([None], "2F005")]),
    (scalar("IF b THEN RETURN x; END IF;", decl="DECLARE b boolean:=x+1>0; "),
     ["int"], "local-boolean", [([2147483647], "22003"), ([0], 0), ([-1], "2F005"), ([None], "2F005")]),
    (scalar("IF b THEN RETURN 7; END IF;", "", "DECLARE b boolean:=NOT FOUND; "),
     [], "local-boolean", [([], 7)]),
    # A loop can read the previous FOUND until it leaves, then publish its own.
    (scalar("FOR i IN 1..x LOOP b:=b OR i=2; END LOOP; IF FOUND AND b THEN RETURN x; END IF;",
            decl="DECLARE b boolean:=false; "), ["int"], "local-boolean",
     [([0], "2F005"), ([1], "2F005"), ([2], 2), ([3], 3), ([None], "22004")]),
    (scalar("FOR i IN 1..x LOOP b:=FOUND; END LOOP; IF FOUND AND NOT b THEN RETURN x; END IF;",
            decl="DECLARE b boolean:=false; "), ["int"], "local-boolean",
     [([0], "2F005"), ([1], 1), ([2], 2), ([None], "22004")]),
    (scalar("WHILE b AND x>0 LOOP x:=x-1; b:=x>2; END LOOP; IF NOT b THEN RETURN x; END IF;",
            decl="DECLARE b boolean:=true; "), ["int"], "local-boolean",
     [([0], "2F005"), ([1], 0), ([2], 1), ([5], 2), ([None], "2F005")]),
    (scalar("<<walk>> FOR i IN 1..x LOOP CONTINUE walk WHEN i<2 OR b; b:=i=2; "
            "EXIT walk WHEN b AND i>0; END LOOP; IF b THEN RETURN x; END IF;",
            decl="DECLARE b boolean:=false; "), ["int"], "local-boolean",
     [([0], "2F005"), ([1], "2F005"), ([2], 2), ([4], 4), ([None], "22004")]),
    (scalar("FOREACH n IN ARRAY a LOOP b:=b OR n IS NULL; END LOOP; IF b AND FOUND THEN RETURN 7; END IF;",
            "a int[]", "DECLARE n int; b boolean:=false; "), ["int[]"], "foreach",
     [([[]], "2F005"), ([[1]], "2F005"), ([[None]], 7), ([[1, None, 3]], 7), ([None], "22004")]),
    # Safe NOT NULL initializers and assignments. A potentially nullable
    # expression still belongs to the earlier compilation check.
    (scalar("IF b THEN RETURN 7; END IF;", decl="DECLARE b boolean NOT NULL:=x IS NULL; "),
     ["int"], "local-boolean", [([None], 7), ([1], "2F005")]),
    (scalar("b:=NOT b; IF b THEN RETURN x; END IF;", decl="DECLARE b boolean NOT NULL:=false; "),
     ["int"], "local-boolean", [([None], None), ([1], 1)]),
    (scalar("IF n>x THEN RETURN n; END IF;", decl="DECLARE n CONSTANT int NOT NULL:=1; "),
     ["int"], "local-integer", [([None], "2F005"), ([0], 1), ([1], "2F005")]),
    # A relation-free PERFORM produces one row even for a NULL projection.
    (scalar("PERFORM x; IF FOUND THEN RETURN x; END IF;"), ["int"], "perform-found",
     [([None], None), ([0], 0), ([-1], -1)]),
    (scalar("PERFORM 1/x; IF FOUND THEN RETURN x; END IF;"), ["int"], "perform-found",
     [([None], None), ([0], "22012"), ([2], 2)]),
    (scalar("PERFORM x>0; IF FOUND THEN RETURN x; END IF;"), ["int"], "perform-found",
     [([None], None), ([0], 0), ([1], 1)]),
    (scalar("PERFORM x+1; FOR i IN 1..x LOOP NULL; END LOOP; IF FOUND THEN RETURN x; END IF;"),
     ["int"], "perform-found", [([None], "22004"), ([0], "2F005"), ([2], 2), ([2147483647], "22003")]),
    (scalar("PERFORM b; b:=FOUND; IF b THEN RETURN x; END IF;", decl="DECLARE b boolean; "),
     ["int"], "perform-found", [([None], None), ([0], 0), ([2], 2)]),
    # A selected NULL sets FOUND. A missing row clears both FOUND and the
    # old value, except in STRICT mode which reports no_data_found.
    (scalar("SELECT x IS NULL INTO b; IF b AND FOUND THEN RETURN 1; END IF;",
            decl="DECLARE b boolean; "), ["int"], "local-boolean", [([None], 1), ([1], "2F005")]),
    (scalar("SELECT x+1 INTO x; IF FOUND THEN RETURN $1; END IF;"), ["int"], "select-into",
     [([None], None), ([0], 1), ([2147483647], "22003")]),
    (scalar("SELECT 1/x INTO x; IF FOUND THEN RETURN f.x; END IF;"), ["int"], "select-into",
     [([None], None), ([0], "22012"), ([1], 1), ([2], 0)]),
    (scalar("SELECT x INTO n WHERE x>0; IF FOUND THEN RETURN n; ELSIF n IS NULL THEN RETURN 4; END IF;",
            decl="DECLARE n int:=42; "), ["int"], "local-integer",
     [([None], 4), ([0], 4), ([1], 1), ([-1], 4)]),
    (scalar("SELECT x INTO STRICT n WHERE x>0; IF FOUND THEN RETURN n; END IF;",
            decl="DECLARE n int; "), ["int"], "local-integer",
     [([None], "P0002"), ([0], "P0002"), ([1], 1), ([-1], "P0002")]),
    (scalar("SELECT x INTO STRICT x WHERE 1/x>0; IF FOUND THEN RETURN $1; END IF;"),
     ["int"], "select-into", [([None], "P0002"), ([0], "22012"), ([1], 1), ([-1], "P0002")]),
    (scalar("SELECT x>0 INTO b WHERE x IS NOT NULL; IF b THEN RETURN 1; "
            "ELSIF NOT FOUND AND b IS NULL THEN RETURN 2; END IF;", decl="DECLARE b boolean:=true; "),
     ["int"], "local-boolean", [([None], 2), ([0], "2F005"), ([1], 1), ([-1], "2F005")]),
    (scalar("PERFORM x; SELECT x INTO x WHERE NOT FOUND; IF NOT FOUND AND x IS NULL THEN RETURN 3; END IF;"),
     ["int"], "perform-found", [([None], 3), ([0], 3), ([1], 3)]),
    # A simple CASE evaluates one reached test, including for a NULL subject.
    (scalar("CASE x WHEN 1/y>0 THEN RETURN 1; ELSE END CASE;", "x boolean,y int"),
     ["boolean", "int"], "case", [([v, 0], "22012") for v in (True, False, None)] +
     [([True, 1], 1), ([False, 2], 1), ([None, 1], "2F005")]),
    (scalar("CASE x WHEN y+1>0 THEN RETURN 2; ELSE END CASE;", "x boolean,y int"),
     ["boolean", "int"], "case", [([v, 2147483647], "22003") for v in (True, False, None)] +
     [([True, 1], 2), ([False, 0], "2F005"), ([None, 0], "2F005")]),
    (scalar("CASE x WHEN (1/y>0) IS NULL THEN RETURN 3; ELSE END CASE;", "x boolean,y int"),
     ["boolean", "int"], "case", [([v, 0], "22012") for v in (True, False, None)] +
     [([True, None], 3), ([False, -1], 3), ([None, None], "2F005")]),
    (scalar("CASE x WHEN (1/y>0)=false THEN RETURN 4; ELSE END CASE;", "x boolean,y int"),
     ["boolean", "int"], "case", [([v, 0], "22012") for v in (True, False, None)] +
     [([False, 1], 4), ([True, -1], 4), ([True, None], "2F005")]),
    (scalar("CASE x WHEN TRUE THEN RETURN 5; WHEN NOT (false=(1/y>0)) THEN RETURN 6; ELSE END CASE;",
            "x boolean,y int"), ["boolean", "int"], "case",
     [([True, 0], 5), ([False, 0], "22012"), ([None, 0], "22012"),
      ([False, 2], 6), ([False, 1], "2F005"), ([None, 1], "2F005")]),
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
    # Compilation still checks every statement, even if the supplied
    # invocation would skip it. A fallback must retain its diagnostic.
    for sql, status, code in [
        (scalar("IF b THEN RETURN 1; END IF;", decl="DECLARE b boolean NOT NULL:=x>0; "),
         "unsupported", "plpgsql_nullable_value"),
        (scalar("IF x=0 THEN b:=NOT b; END IF; IF b THEN RETURN x; END IF;",
                decl="DECLARE b CONSTANT boolean:=false; "), "invalid", "plpgsql_constant"),
        (scalar("SELECT x INTO b; IF b>0 THEN RETURN x; END IF;", decl="DECLARE b CONSTANT int:=1; "),
         "invalid", "plpgsql_constant"),
        (scalar("SELECT x INTO b WHERE x>0; IF b>0 THEN RETURN x; END IF;", decl="DECLARE b int NOT NULL:=1; "),
         "unsupported", "plpgsql_into_no_rows"),
    ]:
        snapshot(path, [1])
        r = assurance(binary, sql, "contract", path)
        require(r["status"] == status and r["diagnostic"]["code"] == code and "invocationFlow" not in r, r)
    # The unchanged body judgment carries no claim about malformed snapshots.
    for source, inputs in [
        # The mutable store has no bigint slots, no expression
        # coercions, and no answer for a nonterminating loop. Reject
        # conflicting argument metadata before searching for a trace.
        (scalar("x:=NOT x; IF x THEN RETURN 3; END IF;", "x boolean"), [1]),
        (scalar("CASE x WHEN 1/y>0,TRUE THEN RETURN 1; ELSE END CASE;", "x boolean,y int"), [True, 0]),
        (scalar("IF (1/x>0)=(2/x>0) THEN RETURN 1; END IF;"), [0]),
        (scalar("IF x AND 1/y>0 THEN RETURN 1; END IF;", "x boolean,y int"), [False, 0]),
        (scalar("IF x OR 1/y>0 THEN RETURN 1; END IF;", "x boolean,y int"), [True, 0]),
        (scalar("SELECT 1/x INTO x WHERE x>0; IF FOUND THEN RETURN x; END IF;"), [0]),
        (scalar("SELECT 1/x INTO x WHERE 2/x>0; IF FOUND THEN RETURN x; END IF;"), [0]),
        (scalar("PERFORM abs(x); IF FOUND THEN RETURN x; END IF;"), [1]),
        (scalar("IF n>0 THEN RETURN x; END IF;", decl="DECLARE n bigint:=x; "), [1]),
        (scalar("IF n>0 THEN RETURN x; END IF;", decl="DECLARE n CONSTANT bigint:=x; "), [1]),
        (scalar("n:=abs(x); IF n>0 THEN RETURN n; END IF;", decl="DECLARE n int; "), [1]),
        (scalar("x:=x+2147483648; IF x>0 THEN RETURN x; END IF;"), [1]),
        (scalar("IF x>0 THEN x:=CAST(x AS bigint); RETURN x; END IF;"), [1]),
        (scalar("WHILE x>0 LOOP x:=x; END LOOP; IF x=0 THEN RETURN x; END IF;"), [1]),
        (scalar("x:=1/x; IF x>0 THEN RETURN x; END IF;"), [1.5]),
        (scalar("x:=1/x; IF x>0 THEN RETURN x; END IF;"), [True]),
        (scalar("x:=1/x; IF x>0 THEN RETURN x; END IF;"), []),
        (FLOW["if-guard"], []), (FLOW["if-guard"], [1, 2]), (FLOW["if-guard"], "1"),
        (FLOW["if-guard"], [True]), (FLOW["if-guard"], [1.5]), (FLOW["if-guard"], ["1"]),
        (FLOW["if-guard"], [-2147483649]), (FLOW["if-guard"], [2147483648]),
        (FLOW["foreach"], [1]), (FLOW["foreach"], [["1"]]), (FLOW["foreach"], [[[1]]]),
        (FLOW["foreach"], [[None, 2147483648]]),
        # Wider operands, competing failures and unresolved or NULL
        # siblings do not justify a specific raised SQLSTATE.
        (scalar("IF x>0 THEN RETURN (1/0)+(x+1); END IF;"), [2147483647]),
        (scalar("IF x>0 THEN RETURN (x%0)+NULL; END IF;"), [1]),
        (scalar("IF x>0 THEN RETURN (x/0)+2147483648; END IF;"), [1]),
        (scalar("IF x>0 THEN RETURN x/2147483648; END IF;"), [1]),
        (scalar("IF x>0 THEN RETURN CAST(x AS bigint)%0; END IF;"), [1]),
        (scalar("CASE 0 WHEN x,1/x THEN RETURN 3; ELSE END CASE;"), [0]),
        (scalar("CASE x WHEN 1/y THEN RETURN 3; ELSE END CASE;", "x int,y int"), [None, 0]),
        (scalar("IF x>0 THEN RETURN x+2147483648; END IF;"), [2147483647]),
        (scalar("IF x>0 THEN RETURN (x+1)+NULL; END IF;"), [2147483647]),
        (scalar("IF x>0 THEN RETURN CAST(1 AS bigint)+(x+1); END IF;"), [2147483647]),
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
        require(r["status"] == "invalid" and r["diagnostic"]["code"] == "postgresql.2F005"
                and r["priorDiagnostic"]["code"] == "routine_plpgsql_fallthrough"
                and r["standaloneEntry"]["rule"] == rule and "invocationFlow" not in r, r)
    path.write_text('{"tables":[]}')
    zero = scalar("IF x>0 THEN RETURN x; END IF;", "", "DECLARE x int:=5; ")
    r = assurance(binary, zero, "contract", path)
    require(r["status"] == "unsupported" and "invocationFlow" not in r, r)
    snapshot(path, [None], routineInvocationNulls=[False])
    r = assurance(binary, scalar("x:=x+1; IF x IS NULL THEN RETURN x; END IF;"), "contract", path)
    require(r["status"] == "unsupported" and "invocationFlow" not in r, r)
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
