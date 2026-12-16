#!/usr/bin/env python3
"""Compare original and canonical aggregate-levels contracts by PostgreSQL 16.15 Parse and Describe.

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


PROFILE = "sqlean-pg16-aggregate-levels-v0.1"
# Display names of the pinned PostgreSQL OIDs observed in this cohort.
TYPES = {
    16: "boolean", 20: "bigint", 23: "integer", 25: "text", 701: "double precision",
    1007: "integer[]", 1016: "bigint[]", 1700: "numeric", 1184: "timestamp with time zone", 2249: "record",
}


VALID = [
    "explain (verbose, costs off)\nselect array(select sum(x+y) s\n            from generate_series(1,3) y group by y order by s)\n  from generate_series(1,3) x;",
    "select array(select sum(x+y) s\n            from generate_series(1,3) y group by y order by s)\n  from generate_series(1,3) x;",
    "select\n    string_agg(distinct 'a', ','),\n    sum((\n        select sum(1)\n        from (values(1)) b(id)\n        where a.id = b.id\n)) from unnest(array[1]) a(id);",
    "select (select count(*)\n        from (values (1)) t0(inner_c))\nfrom (values (2),(3)) t1(outer_c);",
    "select (select count(*) filter (where outer_c <> 0)\n        from (values (1)) t0(inner_c))\nfrom (values (2),(3)) t1(outer_c);",
    "select (select count(inner_c) filter (where outer_c <> 0)\n        from (values (1)) t0(inner_c))\nfrom (values (2),(3)) t1(outer_c);",
    "SELECT (SELECT count(*) FILTER (WHERE a.x > 0) FROM (VALUES(1)) b(x)) AS n FROM (VALUES(2)) a(x)",
    "SELECT (SELECT count(x) FILTER (WHERE a.x > 0) FROM (VALUES(1)) b(x)) FROM (VALUES(2)) a(x)",
    "SELECT (SELECT sum(x) FROM (VALUES(1)) b(x)) FROM (VALUES(2)) a(x)",
    "SELECT ARRAY(SELECT SUM(x+y) AS z FROM (VALUES(1)) b(y) GROUP BY y ORDER BY 1) AS t FROM (VALUES(1)) a(x)",
    "SELECT SUM((SELECT SUM(y+x) FROM (VALUES(2)) b(y))) FROM (VALUES(1)) a(x)",
    "SELECT ARRAY(SELECT percentile_disc(a) WITHIN GROUP (ORDER BY x) FROM (VALUES(0.3,1)) v(a,x) GROUP BY a) FROM generate_series(1,5) g(x)",
    "SELECT SUM((SELECT COUNT(*) FILTER (WHERE x > 0) FROM (VALUES(1)) b(x))) FROM (VALUES(2)) a(x)",
    "SELECT ARRAY(SELECT SUM(x) FROM (VALUES(1)) b(y) GROUP BY y) FROM (VALUES(1)) a(x)",
]
INVALID = [
    ("select p, sum() within group (order by x::float8)  -- error\nfrom generate_series(1,5) x,\n     (values (0::float8),(0.1),(0.25),(0.4),(0.5),(0.6),(0.75),(0.9),(1)) v(p)\ngroup by p order by p;", "42809"),
    ("select p, percentile_cont(p,p)  -- error\nfrom generate_series(1,5) x,\n     (values (0::float8),(0.1),(0.25),(0.4),(0.5),(0.6),(0.75),(0.9),(1)) v(p)\ngroup by p order by p;", "42809"),
    ("select array(select percentile_disc(a) within group (order by x)\n               from (values (0.3),(0.7)) v(a) group by a)\n  from generate_series(1,5) g(x);", "42803"),
    ("select rank(sum(x)) within group (order by x) from generate_series(1,5) x;", "42803"),
    ("SELECT SUM((SELECT SUM(x) FROM (VALUES(2)) b(y))) FROM (VALUES(1)) a(x)", "42803"),
    ("SELECT SUM((SELECT COUNT(*) FILTER (WHERE x <> 0) FROM (VALUES(1)) b(y))) FROM (VALUES(1)) a(x)", "42803"),
    ("SELECT rank(max(x)) WITHIN GROUP (ORDER BY x) FROM generate_series(1,5) x", "42803"),
    ("SELECT percentile_cont(x,x) FROM generate_series(1,5) x", "42809"),
    ("SELECT sum() WITHIN GROUP (ORDER BY x) FROM generate_series(1,5) x", "42809"),
    ("SELECT (SELECT percentile_cont(a) WITHIN GROUP (ORDER BY x) FROM (VALUES(0.3)) v(a) GROUP BY a) FROM generate_series(1,5) g(x)", "42803"),
    ("SELECT SUM((SELECT SUM(x) FROM (VALUES (1)) b(y) WHERE y > 0)) FROM (VALUES(2)) a(x)", "42803"),
]
SCOPED = [
    ("SELECT ARRAY(SELECT SUM(y+x) FROM (VALUES(1)) b(y) GROUP BY x) FROM (VALUES(1)) a(x)", "00000"),
    ("SELECT (SELECT sum(a.x) FROM (VALUES(1)) a(y)) FROM (VALUES(2)) a(x)", "42703"),
    ("SELECT (SELECT sum(x) FROM (VALUES(1,2)) b(x,x)) FROM (VALUES(2)) a(x)", "42702"),
    ("SELECT (SELECT count(*) FILTER (WHERE x <> 0) FROM (VALUES(1)) b(y) WHERE x = y) FROM (VALUES(2)) a(x)", "42803"),
    ("SELECT SUM((SELECT SUM('abc'::int) FROM (VALUES (1)) a(x)))", "22P02"),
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
    with connection(args) as pg, TemporaryDirectory(prefix="sqlean-aggregate-levels-") as tmp:
        with psycopg.connect(host=pg[pg.index("-h")+1], user=pg[pg.index("-U")+1], dbname="postgres",
                             autocommit=True, options="-c default_transaction_read_only=on") as conn:
            require(conn.info.server_version == 160015, "expected PostgreSQL 16.15")
            count = controls(args.binary, conn, Path(tmp) / "explicit.json")
    print(f"PASS: {count} aggregate-level controls, Parse and Describe only")


if __name__ == "__main__":
    main()
