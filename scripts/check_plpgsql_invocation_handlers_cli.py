#!/usr/bin/env python3
"""Compare PL/pgSQL handler selection, scalar state and rethrows on PostgreSQL 16.15."""
import argparse
from pathlib import Path
from tempfile import TemporaryDirectory

from check_plpgsql_invocation_flow_cli import (
    EXE, assurance, connection, fingerprint, native, observe, require, scalar, snapshot, typed, verify,
)

REVIEWED = "ae4e5e671e89cc2a387e00cc5c603f445a27b6d0e399264c425a8cef0804a370"


def single(body, cases, *, rule="exception-block", decl=""):
    return scalar(body, decl=decl), ["int"], rule, [([x], y) for x, y in cases]


# All 239 new outcomes were deferred as routine_plpgsql_fallthrough under both
# spellings by the previous parser with the exact supplied argument vector.
END = "2F005"
DIV = "22012"
OVER = "22003"
MAX = 2147483647
MIN = -2147483648


def protected(predicate, result):
    return single("PERFORM 4/x; EXCEPTION WHEN " + predicate + " THEN RETURN 91;",
                  [(0, result), (1, END), (-1, END), (None, END)])


def raised(command, handlers, result):
    return single("IF x=0 THEN " + command + "; END IF; EXCEPTION " + handlers,
                  [(0, result), (1, END), (None, END)])


PROGRAMS = [
    protected("division_by_zero", 91),
    protected("data_exception", 91),
    protected("SQLSTATE '22012'", 91),
    protected("SQLSTATE '22000'", 91),
    protected("numeric_value_out_of_range OR division_by_zero", 91),
    protected("OTHERS", 91),
    protected("numeric_value_out_of_range", DIV),
    protected("SQLSTATE '23000'", DIV),
    single("PERFORM 1/x; EXCEPTION WHEN data_exception THEN RETURN 2; "
           "WHEN division_by_zero THEN RETURN 3; WHEN OTHERS THEN RETURN 4;",
           [(0, 2), (1, END), (None, END)]),
    single("PERFORM (x+1)/x; EXCEPTION WHEN division_by_zero THEN RETURN 1; "
           "WHEN numeric_value_out_of_range THEN RETURN 2; WHEN OTHERS THEN RETURN 3;",
           [(0, 1), (MAX, 2), (-1, END), (None, END)]),
    single("RETURN 8/x; EXCEPTION WHEN division_by_zero THEN NULL;",
           [(0, END), (3, 2), (-3, -2), (None, None)]),
    single("RETURN x/(-1); EXCEPTION WHEN numeric_value_out_of_range THEN NULL;",
           [(MIN, END), (4, -4), (-4, 4), (None, None)]),
    single("IF 1/x>0 THEN RETURN 9; END IF; EXCEPTION WHEN division_by_zero THEN RETURN 4;",
           [(0, 4), (1, 9), (2, END), (None, END)]),
    single("CASE x WHEN 1 THEN NULL; WHEN 2 THEN RETURN 8; END CASE; "
           "EXCEPTION WHEN case_not_found THEN RETURN 7;",
           [(0, 7), (1, END), (2, 8), (None, 7)]),
    single("FOR i IN x..2 LOOP RETURN i; END LOOP; EXCEPTION WHEN null_value_not_allowed THEN RETURN 7;",
           [(0, 0), (2, 2), (3, END), (None, 7)]),
    single("FOR i IN 1..2 BY x LOOP NULL; END LOOP; EXCEPTION WHEN invalid_parameter_value THEN RETURN 1; "
           "WHEN SQLSTATE '22004' THEN RETURN 2;", [(0, 1), (1, END), (-1, 1), (None, 2)]),
    (scalar("FOREACH n IN ARRAY a LOOP RETURN n; END LOOP; EXCEPTION WHEN null_value_not_allowed THEN RETURN 7;",
            "a int[]", "DECLARE n int; "), ["int[]"], "exception-block",
     [([None], 7), ([[]], END), ([[1, 2]], 1), ([[None, 2]], None)]),

    # Assignment and initialization are separate effects. The failing
    # initializer cannot be caught by its own block.
    single("x:=x+1; PERFORM 1/x; EXCEPTION WHEN division_by_zero THEN RETURN x; "
           "WHEN numeric_value_out_of_range THEN RETURN x;", [(-1, 0), (MAX, MAX), (2, END), (None, END)]),
    single("n:=7; n:=4/x; IF n>0 THEN RETURN n; END IF; "
           "EXCEPTION WHEN division_by_zero THEN RETURN n;", [(0, 7), (2, 2), (-2, END), (None, END)],
           decl="DECLARE n int:=9; "),
    single("b:=x>0; PERFORM 1/x; EXCEPTION WHEN division_by_zero THEN IF b THEN RETURN 8; ELSE RETURN 9; END IF;",
           [(0, 9), (1, END), (None, END)], decl="DECLARE b boolean:=true; "),
    single("IF n>2 THEN RETURN n; END IF; EXCEPTION WHEN division_by_zero THEN RETURN 9;",
           [(0, DIV), (-1, END), (1, 3), (None, END)], decl="DECLARE n int:=3/x; "),
    single("DECLARE n int:=17; q int:=3/x; BEGIN IF q>0 THEN RETURN n; END IF; "
           "EXCEPTION WHEN division_by_zero THEN RETURN 18; END; EXCEPTION WHEN division_by_zero THEN RETURN z;",
           [(0, 19), (1, 17), (-1, END), (None, END)], decl="DECLARE z int:=19; "),
    single("BEGIN x:=x+1; PERFORM 4/x; EXCEPTION WHEN division_by_zero THEN x:=7; END; "
           "IF x>0 THEN RETURN $1; END IF;",
           [(-2, END), (-1, 7), (1, 2), (MAX, OVER), (None, END)], rule="exception-block"),
    single("BEGIN n:=x+2; PERFORM 4/x; EXCEPTION WHEN division_by_zero THEN n:=n+5; END; "
           "IF n>0 THEN RETURN n; END IF;", [(0, 7), (-2, END), (2, 4), (MAX, OVER), (None, END)],
           decl="DECLARE n int:=1; ", rule="local-integer"),
    single("BEGIN PERFORM 4/x; EXCEPTION WHEN division_by_zero THEN x:=7; END; "
           "PERFORM 1/(x-7); EXCEPTION WHEN division_by_zero THEN RETURN x;",
           [(0, 7), (7, 7), (1, END), (None, END)]),

    # A failure cannot visit a sibling handler. The outer handler sees
    # the nearest rethrow, including after an inner recovery.
    single("PERFORM 3/x; EXCEPTION WHEN division_by_zero THEN RAISE; WHEN OTHERS THEN RETURN 1;",
           [(0, DIV), (1, END), (None, END)]),
    single("BEGIN PERFORM 3/x; EXCEPTION WHEN division_by_zero THEN RAISE; END; "
           "EXCEPTION WHEN division_by_zero THEN RETURN 1;", [(0, 1), (1, END), (None, END)]),
    single("BEGIN PERFORM 3/x; EXCEPTION WHEN no_data_found THEN RETURN 2; END; "
           "EXCEPTION WHEN division_by_zero THEN RETURN 3;", [(0, 3), (1, END), (None, END)]),
    single("BEGIN PERFORM 3/x; EXCEPTION WHEN division_by_zero THEN RAISE EXCEPTION 'new'; "
           "WHEN raise_exception THEN RETURN 1; END; EXCEPTION WHEN raise_exception THEN RETURN 2;",
           [(0, 2), (1, END), (None, END)]),
    single("PERFORM 3/x; EXCEPTION WHEN division_by_zero THEN BEGIN RAISE EXCEPTION 'inner'; "
           "EXCEPTION WHEN raise_exception THEN NULL; END; RAISE;", [(0, DIV), (1, END), (None, END)]),
    single("PERFORM 3/x; EXCEPTION WHEN division_by_zero THEN BEGIN RAISE EXCEPTION 'inner'; "
           "EXCEPTION WHEN raise_exception THEN RAISE; END;", [(0, "P0001"), (1, END), (None, END)]),
    single("PERFORM 3/x; EXCEPTION WHEN OTHERS THEN IF SQLSTATE='22012' THEN RETURN 1; END IF;",
           [(0, 1), (1, END), (None, END)]),
    single("PERFORM (x+1)/x; EXCEPTION WHEN OTHERS THEN IF '22012'<>SQLSTATE THEN RETURN 2; "
           "ELSE RETURN 3; END IF;", [(0, 3), (MAX, 2), (2, END), (None, END)]),
    single("BEGIN PERFORM 3/x; EXCEPTION WHEN division_by_zero THEN IF x=0 THEN RAISE; END IF; END; "
           "EXCEPTION WHEN OTHERS THEN RETURN 5;", [(0, 5), (1, END), (None, END)]),

    # FOUND reflects completed operations. An aborted FOR never writes its
    # final flag. SELECT INTO STRICT clears FOUND and keeps its old target.
    single("PERFORM 1/x; EXCEPTION WHEN OTHERS THEN IF FOUND THEN RETURN 1; ELSE RETURN 0; END IF;",
           [(0, 0), (1, END), (None, END)]),
    single("PERFORM 1; PERFORM 1/x; EXCEPTION WHEN OTHERS THEN IF FOUND THEN RETURN 1; ELSE RETURN 0; END IF;",
           [(0, 1), (1, END), (None, END)]),
    single("FOR i IN 1..2 LOOP PERFORM 1/x; END LOOP; "
           "EXCEPTION WHEN division_by_zero THEN IF FOUND THEN RETURN 1; ELSE RETURN 0; END IF;",
           [(0, 0), (1, END), (None, END)]),
    single("PERFORM 1; SELECT 5 INTO STRICT x WHERE x>0; EXCEPTION WHEN no_data_found THEN "
           "IF FOUND THEN RETURN 7; ELSE RETURN x; END IF;", [(0, 0), (-2, -2), (1, END), (None, None)]),
    single("PERFORM 1; SELECT 3/x INTO x; EXCEPTION WHEN division_by_zero THEN "
           "IF FOUND THEN RETURN x; ELSE RETURN 8; END IF;", [(0, 0), (1, END), (None, END)]),
    single("SELECT 4 INTO STRICT x WHERE x>0; EXCEPTION WHEN plpgsql_error THEN RETURN 11;",
           [(0, 11), (1, END), (-1, 11), (None, 11)]),
    single("FOR i IN 1..x LOOP BEGIN PERFORM 1/(i-2); EXCEPTION WHEN division_by_zero THEN EXIT; END; END LOOP; "
           "IF FOUND THEN RETURN 99; END IF;", [(0, END), (1, 99), (3, 99), (None, "22004")],
           rule="integer-range"),
    single("FOR i IN 1..x LOOP BEGIN PERFORM 1/(i-2); EXCEPTION WHEN division_by_zero THEN CONTINUE; END; "
           "n:=n+i; END LOOP; IF n>0 THEN RETURN n; END IF;",
           [(0, END), (1, 1), (2, 1), (3, 4), (None, "22004")], decl="DECLARE n int:=0; ", rule="local-integer"),

    raised("RAISE EXCEPTION 'bad'", "WHEN raise_exception THEN RETURN 1;", 1),
    raised("RAISE EXCEPTION 'bad'", "WHEN division_by_zero THEN RETURN 1;", "P0001"),
    raised("RAISE division_by_zero", "WHEN data_exception THEN RETURN 2;", 2),
    raised("RAISE numeric_value_out_of_range", "WHEN division_by_zero THEN RETURN 2;", OVER),
    raised("RAISE SQLSTATE 'PX123'", "WHEN SQLSTATE 'PX000' THEN RETURN 3;", 3),
    raised("RAISE SQLSTATE 'PX123'", "WHEN SQLSTATE 'PX100' THEN RETURN 3;", "PX123"),
    raised("RAISE SQLSTATE '00000'", "WHEN raise_exception THEN RETURN 4;", 4),
    raised("RAISE SQLSTATE 'P0004'", "WHEN OTHERS THEN RETURN 1; WHEN assert_failure THEN RETURN 4;", 4),
    raised("RAISE SQLSTATE '57014'", "WHEN OTHERS THEN RETURN 1; WHEN query_canceled THEN RETURN 5;", 5),
    raised("RAISE SQLSTATE 'P0004'", "WHEN OTHERS THEN RETURN 1;", "P0004"),
    raised("RAISE SQLSTATE '57014'", "WHEN OTHERS THEN RETURN 1;", "57014"),
    raised("RAISE EXCEPTION 'bad' USING ERRCODE='division_by_zero'", "WHEN division_by_zero THEN RETURN 6;", 6),
    raised("RAISE USING MESSAGE='bad', ERRCODE='ZZ123'", "WHEN SQLSTATE 'ZZ123' THEN RETURN 7;", 7),
    raised("RAISE SQLSTATE '00000' USING ERRCODE='23505'", "WHEN unique_violation THEN RETURN 8;", 8),
    raised("RAISE SQLSTATE '22003' USING DETAIL='bad'", "WHEN numeric_value_out_of_range THEN RETURN 9;", 9),
    raised("RAISE EXCEPTION 'argument %', x", "WHEN raise_exception THEN RETURN 10;", 10),
    raised("RAISE EXCEPTION 'failed %', 1/x", "WHEN division_by_zero THEN RETURN 11;", 11),
    raised("RAISE EXCEPTION 'failed %', x USING ERRCODE='PX987'", "WHEN SQLSTATE 'PX987' THEN RETURN 12;", 12),
    raised("RAISE EXCEPTION 'failed % %', 1/x, x+1 USING ERRCODE='PX987'",
           "WHEN SQLSTATE 'PX987' THEN RETURN 12; WHEN division_by_zero THEN RETURN 13;", 13),
    single("RAISE WARNING 'argument %', 1/x; IF FOUND THEN RETURN 42; END IF; "
           "EXCEPTION WHEN division_by_zero THEN RETURN 14;", [(0, 14), (1, END), (None, END)]),
    single("PERFORM 42; RAISE NOTICE '%% and %', 1/x; IF x>0 AND FOUND THEN RETURN 15; END IF; "
           "EXCEPTION WHEN division_by_zero THEN IF FOUND THEN RETURN 16; END IF;",
           [(0, 16), (1, 15), (None, END)]),
    single("RAISE NOTICE 'first % second %', (x+1), 1/x; "
           "EXCEPTION WHEN division_by_zero THEN RETURN 17; WHEN numeric_value_out_of_range THEN RETURN 18;",
           [(0, 17), (MAX, 18), (1, END), (None, END)]),
    single("RAISE WARNING 'first % second %', 1/x, (x+1); "
           "EXCEPTION WHEN division_by_zero THEN RETURN 17; WHEN numeric_value_out_of_range THEN RETURN 18;",
           [(0, 17), (MAX, 18), (1, END), (None, END)]),
    single("RAISE EXCEPTION 'arguments % %', x, 1/x; EXCEPTION WHEN division_by_zero THEN "
           "RETURN 19; WHEN raise_exception THEN IF x>0 THEN RETURN 20; END IF;",
           [(0, 19), (1, 20), (-1, END), (None, END)]),
    # A zero handler code acts as OTHERS, unlike a zero code in RAISE.
    protected("SQLSTATE '00000'", 91),
    single("PERFORM 1/x; EXCEPTION WHEN SQLSTATE '00000' THEN NULL; WHEN OTHERS THEN RETURN 7;",
           [(0, END)]),
    raised("RAISE SQLSTATE 'P0004'", "WHEN SQLSTATE '00000' THEN RETURN 1;", "P0004"),
    raised("RAISE SQLSTATE '57014'", "WHEN SQLSTATE '00000' THEN RETURN 1;", "57014"),
]


def forms(binary):
    rows = []
    for src, types, rule, vectors in PROGRAMS:
        doc = typed(binary, src)
        rendered = doc["canonical"]
        other = typed(binary, rendered)
        require(doc["ast"] == other["ast"] and rendered == other["canonical"], src)
        rows.append((src, rendered, types, rule, vectors))
    return rows


def guard_inputs():
    # Dynamic option values, failure inside an unsupported command and
    # unsupplied or malformed arguments cannot be rescued by OTHERS.
    return [
        (scalar("IF x=0 THEN RAISE EXCEPTION 'value %', abs(x); END IF; "
                "EXCEPTION WHEN OTHERS THEN RETURN 3;"), [0]),
        (scalar("IF x=0 THEN RAISE EXCEPTION 'bad' USING DETAIL='x'||x; END IF; "
                "EXCEPTION WHEN OTHERS THEN RETURN 4;"), [0]),
        (scalar("PERFORM abs(x); EXCEPTION WHEN OTHERS THEN RETURN 4;"), [MIN]),
        (scalar("PERFORM 4/x; EXCEPTION WHEN OTHERS THEN RETURN 3;"), []),
        (scalar("PERFORM 4/x; EXCEPTION WHEN OTHERS THEN RETURN 3;"), [True]),
        (scalar("PERFORM 4/x; EXCEPTION WHEN OTHERS THEN RETURN 3;"), [MAX+1]),
        (scalar("SELECT 4/x INTO x WHERE 1/x>0; EXCEPTION WHEN OTHERS THEN RETURN 3;"), [0]),
        (scalar("PERFORM 4/x; EXCEPTION WHEN OTHERS THEN "
                "IF SQLERRM='division by zero' THEN RETURN 1; END IF;"), [0]),
        (scalar("PERFORM 4/x; EXCEPTION WHEN OTHERS THEN RETURN 1; "
                "WHEN division_by_zero THEN RETURN 2;", decl="DECLARE sqlstate int; "), [0]),
    ]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--local-bin", required=True)
    args = parser.parse_args()
    rows = forms(args.binary)
    require(fingerprint(rows) == REVIEWED, "unexpected handler functions, arguments or renderings")
    with TemporaryDirectory() as folder, connection(args) as pg:
        require(native(pg, "SHOW server_version_num") == "160015", "expected PostgreSQL 16.15")
        path = Path(folder) / "arguments.json"
        for src, canonical, types, rule, vectors in rows:
            for sql in (src, canonical):
                native(pg, "BEGIN;" + sql + ";ROLLBACK")
                for inputs, expected in vectors:
                    verify(args.binary, path, sql, rule, inputs, expected, False)
                    observe(pg, src, sql, types, inputs, expected)
        for sql, inputs in guard_inputs():
            snapshot(path, inputs)
            for spelling in (sql, typed(args.binary, sql)["canonical"]):
                for tier in ("contract", "checked"):
                    r = assurance(args.binary, spelling, tier, path)
                    require(r["status"] == "unsupported" and "invocationFlow" not in r, (sql, inputs, r))
    print(f"Verified {len(rows)} PL/pgSQL handler pairs with {sum(len(r[-1]) for r in rows)} "
          "argument vectors and independent registration checks on PostgreSQL 16.15")


if __name__ == "__main__":
    main()
