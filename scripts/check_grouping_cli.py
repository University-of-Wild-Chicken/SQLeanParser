#!/usr/bin/env python3
"""Compare original and canonical grouping contracts by PostgreSQL 16.15 Parse and Describe.

Candidate queries, including EXPLAIN, are
never bound or executed. The server returns a descriptor or an SQLSTATE.
"""

import argparse
from pathlib import Path
from tempfile import TemporaryDirectory

from check_assurance_cli import EXE
from check_initial_expressions_cli import typed
from check_initial_relation_audit_cli import check_tiers, public
from check_postgresql_cli import connection
from check_postgresql_grammar_cli import require


PROFILE = "sqlean-pg16-grouping-v0.1"
# Display names of the pinned PostgreSQL OIDs observed in this cohort.
TYPES = {
    16: "boolean", 20: "bigint", 23: "integer", 25: "text", 701: "double precision",
    1007: "integer[]", 1184: "timestamp with time zone", 2249: "record",
}


VALID = [
    "SELECT (\n  SELECT (\n    SELECT GROUPING(a,b) FROM (VALUES (1)) v2(c)\n  ) FROM (VALUES (1,2)) v1(a,b) GROUP BY (a,b)\n) FROM (VALUES(6,7)) v3(e,f) GROUP BY ROLLUP(e,f);",
    "SELECT (\n  SELECT (\n    SELECT GROUPING(e,f) FROM (VALUES (1)) v2(c)\n  ) FROM (VALUES (1,2)) v1(a,b) GROUP BY (a,b)\n) FROM (VALUES(6,7)) v3(e,f) GROUP BY ROLLUP(e,f);",
    "select grouping(a), a, array_agg(b),\n       rank(a) within group (order by b nulls first),\n       rank(a) within group (order by b nulls last)\n  from (values (1,1),(1,4),(1,5),(3,1),(3,2)) v(a,b)\n group by rollup (a) order by a;",
    "explain (costs off)\nselect g as alias1, g as alias2\n  from generate_series(1,3) g\n group by alias1, rollup(alias2);",
    "select g as alias1, g as alias2\n  from generate_series(1,3) g\n group by alias1, rollup(alias2);",
    "select (x+y)*1, sum(z)\n from (select 1 as x, 2 as y, 3 as z) s\n group by grouping sets (x+y, x);",
    "select(select (select grouping(a,b) from (values (1)) v2(c)) from (values (1,2)) v1(a,b) group by (a,b)) from (values(6,7)) v3(e,f) GROUP BY ROLLUP(e,f);",
    "select(select (select grouping(e,f) from (values (1)) v2(c)) from (values (1,2)) v1(a,b) group by (a,b)) from (values(6,7)) v3(e,f) GROUP BY ROLLUP(e,f);",
    "select(select (select grouping(c) from (values (1)) v2(c) GROUP BY c) from (values (1,2)) v1(a,b) group by (a,b)) from (values(6,7)) v3(e,f) GROUP BY ROLLUP(e,f);",
    "select(select (select grouping(a,b) from (values (1)) v2(c)) from (values (1,2)) v1(a,b) group by (a,b)) from (values(6,7)) v3(e,f) GROUP BY ROLLUP((e+1),(f+1));",
    "select(select (select grouping(a,b) from (values (1)) v2(c)) from (values (1,2)) v1(a,b) group by (a,b)) from (values(6,7)) v3(e,f) GROUP BY CUBE((e+1),(f+1)) ORDER BY (e+1),(f+1);",
    "select v||'a', case grouping(v||'a') when 1 then 1 else 0 end, count(*)\n  from unnest(array[1,1], array['a','b']) u(i,v)\n group by rollup(i, v||'a') order by 1,3;",
    "select v||'a', case when grouping(v||'a') = 1 then 1 else 0 end, count(*)\n  from unnest(array[1,1], array['a','b']) u(i,v)\n group by rollup(i, v||'a') order by 1,3;",
    "select distinct a, b, c\nfrom (values (1, 2, 3), (4, null, 6), (7, 8, 9)) as t (a, b, c)\ngroup by rollup(a, b), rollup(a, c)\norder by a, b, c;",
    "explain (costs off)\nselect (select grouping(v1)) from (values ((select 1))) v(v1) group by cube(v1);",
    "select (select grouping(v1)) from (values ((select 1))) v(v1) group by cube(v1);",
    "explain (costs off)\nselect (select grouping(v1)) from (values ((select 1))) v(v1) group by v1;",
    "select (select grouping(v1)) from (values ((select 1))) v(v1) group by v1;",
    "SELECT (SELECT GROUPING(a.x) FROM (VALUES (2)) b(x)) FROM (VALUES (1)) a(x) GROUP BY CUBE(a.x)",
    "SELECT GROUPING(x+y), (x+y)*1 FROM (VALUES(1,2)) v(x,y) GROUP BY GROUPING SETS (x+y,x)",
]
INVALID = [
    ("SELECT (SELECT GROUPING(x)) FROM (VALUES (1,2)) v(x,y) GROUP BY ROLLUP(y)", "42803"),
    ("SELECT (SELECT GROUPING(x) FROM (VALUES (2)) b(x)) FROM (VALUES (1)) a(x) GROUP BY CUBE(x)", "42803"),
    ("SELECT (SELECT GROUPING(x,y) FROM (VALUES (2)) b(y) GROUP BY y) FROM (VALUES (1)) a(x) GROUP BY CUBE(x)", "42803"),
    ("SELECT GROUPING(a) FROM (VALUES (1,2)) t(a,b) GROUP BY GROUPING SETS (a + b,b)", "42803"),
    ("SELECT GROUPING(x,x,x,x,x,x,x,x,x,x,x,x,x,x,x,x,x,x,x,x,x,x,x,x,x,x,x,x,x,x,x,x) FROM (VALUES(1)) v(x) GROUP BY ROLLUP(x)", "54023"),
    ("SELECT GROUPING(x) FROM (VALUES(1)) v(x) GROUP BY CUBE(x,x,x,x,x,x,x,x,x,x,x,x,x)", "54011"),
]
SCOPED = [
    ("SELECT (SELECT GROUPING(a.x) FROM (VALUES (2)) a(y)) FROM (VALUES (1)) a(x) GROUP BY CUBE(x)", "42703"),
    ("SELECT x AS x, y AS x FROM (VALUES (1,2)) v(x,y) GROUP BY ROLLUP(x,y) ORDER BY x", "42702"),
    ("SELECT x AS z, y AS z FROM (VALUES (1,2)) v(x,y) GROUP BY ROLLUP(z)", "42702"),
    ("SELECT x AS y FROM (VALUES (1,2)) v(x,y) GROUP BY ROLLUP(y)", "42803"),
    ("SELECT x AS z FROM (VALUES (1,2)) v(x,y) GROUP BY CUBE(2)", "42P10"),
]


def describe(conn, sql):
    from psycopg import pq
    prepared = conn.pgconn.prepare(b"", sql.encode())
    if prepared.status == pq.ExecStatus.FATAL_ERROR:
        return prepared.error_field(pq.DiagnosticField.SQLSTATE).decode(), []
    require(prepared.status == pq.ExecStatus.COMMAND_OK, sql)
    desc = conn.pgconn.describe_prepared(b"")
    require(desc.status == pq.ExecStatus.COMMAND_OK and desc.nparams == 0, sql)
    return "00000", [[desc.fname(i).decode(), TYPES[desc.ftype(i)]] for i in range(desc.nfields)]


def controls(binary, conn, explicit):
    explicit.write_text('{"tables":[]}')
    cases = [(q, "00000", "valid") for q in VALID] + [(q, code, "invalid") for q, code in INVALID]
    cases.extend((q, code, "valid" if code == "00000" else "invalid") for q, code in SCOPED)
    for source, expected, status in cases:
        contract, canonical = typed(binary, source)
        second, again = typed(binary, canonical)
        require(contract == second and canonical == again, (source, contract, second))
        require(contract["status"] == status, (source, contract))
        native = describe(conn, source)
        require(native[0] == expected and native == describe(conn, canonical), (source, expected, native))
        if (source, expected) in SCOPED:
            require(contract["profile"] == "sqlean-pg16-query-scopes-v0.1", (source, contract))
        answer = {"status": status, "profile": contract["profile"]}
        if status == "invalid":
            answer["code"] = "postgresql." + expected
        for form in (source, canonical):
            check_tiers(public(binary, form, canonical, True), answer, {"columns": native[1]}, True, form)
    # Supplying even an empty schema bypasses the initial-catalog fallback.
    for source in [VALID[0], INVALID[0][0]]:
        scoped, _ = typed(binary, source, explicit)
        require(scoped["profile"] != PROFILE, (source, scoped))
    return len(cases)


def main():
    import psycopg
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--local-bin", type=Path, required=True)
    args = parser.parse_args()
    with connection(args) as pg, TemporaryDirectory(prefix="sqlean-grouping-") as tmp:
        with psycopg.connect(host=pg[pg.index("-h")+1], user=pg[pg.index("-U")+1], dbname="postgres",
                             autocommit=True, options="-c default_transaction_read_only=on") as conn:
            require(conn.info.server_version == 160015, "expected PostgreSQL 16.15")
            count = controls(args.binary, conn, Path(tmp) / "explicit.json")
    print(f"PASS: {count} grouping scope controls, Parse and Describe only")


if __name__ == "__main__":
    main()
