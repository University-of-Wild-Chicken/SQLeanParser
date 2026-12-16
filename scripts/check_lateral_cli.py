#!/usr/bin/env python3
"""Compare original and canonical scope contracts by PostgreSQL 16.15 Parse and Describe.

Candidate queries, including EXPLAIN and directory listing functions, are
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


PROFILE = "sqlean-pg16-lateral-v0.1"
# Display names of the pinned PostgreSQL OIDs observed in this cohort.
TYPES = {
    16: "boolean", 20: "bigint", 23: "integer", 25: "text", 701: "double precision",
    1007: "integer[]", 1184: "timestamp with time zone", 2249: "record",
}


VALID = [
    "SELECT * FROM (VALUES (1)) v(x), LATERAL (SELECT x FROM (VALUES (2)) v(y)) q",
    "SELECT * FROM (VALUES (1)) v(x), LATERAL (SELECT 1 OFFSET x) q",
    "SELECT * FROM (VALUES (1)) v(x), LATERAL (SELECT 1 FROM (VALUES(2)) v(y) LIMIT x) q",
    "SELECT * FROM (VALUES (1)) v(x), LATERAL (SELECT x, v.*) q",
    "SELECT * FROM (VALUES (1)) v(x), LATERAL (SELECT * FROM generate_series(1,v.x)) q",
    "SELECT * FROM (VALUES (1)) v(x), LATERAL generate_series(1,v.x) WITH ORDINALITY q",
    "SELECT * FROM (VALUES (1)) v(x), LATERAL (SELECT x FROM (VALUES(2)) b(x)) q",
    "SELECT * FROM (VALUES (1)) v(x), LATERAL (SELECT (SELECT x) n) q",
    "SELECT * FROM (VALUES (1)) v(x), LATERAL (SELECT (SELECT v.x) n) q",
    "SELECT * FROM LATERAL (VALUES (1))",
    "SELECT * FROM LATERAL (SELECT 1 AS id) q",
    "SELECT * FROM (VALUES (1)) a(lb), LATERAL (VALUES (lb)) b(copy)",
    "SELECT * FROM (VALUES (1)) a(x), LATERAL (SELECT a.x + 2, 3) q(x,y)",
    "SELECT x, z FROM (SELECT 1 AS x) t LEFT JOIN (SELECT 2 AS y) s ON TRUE, LATERAL (SELECT s.y AS z LIMIT 1) u",
    "SELECT * FROM (SELECT 0 AS z) l LEFT JOIN (SELECT true AS a) r ON TRUE, LATERAL (SELECT true AS b UNION ALL SELECT a AS b) s WHERE b",
    "SELECT * FROM (SELECT 1 AS x) l LEFT JOIN LATERAL (SELECT x+1 AS y WHERE false) r ON true",
    "EXPLAIN (COSTS OFF) SELECT * FROM (VALUES (1)) t(i), LATERAL (SELECT t.i+1 AS j) u",
    "SELECT i,j,s FROM generate_series(1,3) i,LATERAL (SELECT j,sum(i+j) s FROM generate_series(1,3) j GROUP BY j) r ORDER BY 1,2",
    "SELECT x.i FROM (VALUES(1)) v(i),LATERAL (SELECT v.i+1,2) x(i,j) CROSS JOIN generate_series(x.j,x.j) g GROUP BY GROUPING SETS(1,1)",
    "SELECT * FROM (VALUES(1,ARRAY[10,20])) v(i,a) LEFT JOIN unnest(a) u(x) ON u.x=v.i",
    "SELECT * FROM (VALUES(1)) v(x), LATERAL (SELECT x,* FROM (VALUES(10)) w(y) LEFT JOIN generate_series(x,2+y/5) f(i) ON y+i<50 OFFSET 0) q",
    "SELECT * FROM (VALUES(1)) v(x) LEFT JOIN LATERAL (SELECT * FROM generate_series(1,x) s FULL JOIN generate_series(1,v.x) t ON false) u ON true",
    "SELECT * FROM (VALUES(1)) v(x) LEFT JOIN LATERAL (SELECT * FROM generate_series(1,v.x) s LEFT JOIN LATERAL (SELECT * FROM generate_series(1,s) t LEFT JOIN generate_series(1,t) u ON true) q ON true) z ON true",
    "SELECT (SELECT n FROM (VALUES(1)) x,(SELECT n FROM generate_series(1,10) n ORDER BY n LIMIT 1 OFFSET s-1) y) z FROM generate_series(1,10) s",
    "SELECT ARRAY(SELECT f.i FROM ((SELECT d+g.i FROM generate_series(1,3) d ORDER BY 1) UNION ALL (SELECT g.i)) f(i) ORDER BY f.i LIMIT 2) FROM generate_series(1,3) g(i)",
    "SELECT q.x FROM generate_series(1,3) g(i), LATERAL (VALUES ((SELECT g.i+1)),(g.i+10)) q(x) WHERE (SELECT q.x)<5",
    "SELECT x,x FROM (SELECT (SELECT now() WHERE y=y) x FROM (VALUES(1)) v(y)) ss",
    "SELECT x,x FROM (SELECT (SELECT random() WHERE y=y) x FROM (VALUES(1)) v(y)) ss",
    "SELECT oper,width_bucket(oper,lo,hi,n) FROM (SELECT 1.797e+308::float8 big) v,LATERAL (VALUES(10.5::float8,-big,big,1),(big/4,-big/2,big/2,10)) s(oper,lo,hi,n)",
    "SELECT count(*) > 0 AS ok FROM (SELECT pg_ls_waldir()) s",
    "SELECT * FROM (SELECT pg_ls_dir('.') a) s WHERE a='base' LIMIT 1",
    "SELECT * FROM (SELECT 1 AS t,generate_series(1,5) AS x UNION SELECT 2,4) s WHERE x<4 ORDER BY x",
    "SELECT * FROM (VALUES (1,2)) v(x,x),LATERAL (SELECT v.x FROM (VALUES(2)) v(x)) q",
]
INVALID = [
    ("SELECT * FROM (VALUES (1)) v(x) RIGHT JOIN LATERAL (SELECT v.x) q ON true", "42P10"),
    ("SELECT * FROM (VALUES (1)) v(x) FULL JOIN LATERAL (SELECT x) q ON true", "42P10"),
    ("SELECT * FROM (VALUES (1)) v(x) RIGHT JOIN LATERAL (SELECT v.nosuch) q ON true", "42P10"),
    ("SELECT * FROM (VALUES (1)) v(x) LEFT JOIN LATERAL (SELECT v.z) q ON true", "42703"),
    ("SELECT * FROM (VALUES (1)) v(x) LEFT JOIN LATERAL (SELECT x FROM (VALUES(2,3)) b(x,x)) q ON true", "42702"),
    ("SELECT * FROM (VALUES (1)) v(x), LATERAL (SELECT no_such) q", "42703"),
    ("SELECT * FROM (VALUES (1)) v(x), LATERAL (SELECT *) q", "42601"),
    ("SELECT * FROM (VALUES (1)) v(x), LATERAL (SELECT x) q(a,b)", "42P10"),
    ("SELECT * FROM (VALUES (1)) v(x), LATERAL (SELECT x) v", "42712"),
    ("SELECT * FROM (VALUES (1)) v(x), LATERAL (SELECT x FROM no_such_table) q", "42P01"),
    ("SELECT * FROM (VALUES (1)) v(x), LATERAL (SELECT nobody.x) q", "42P01"),
    ("SELECT * FROM (VALUES (1)) v(x), LATERAL (SELECT v.x FROM (VALUES (2)) v(y)) q", "42703"),
    ("SELECT * FROM (VALUES (1)) v(x), LATERAL (SELECT 1 FROM (VALUES(2)) w(x) OFFSET x) q", "42P10"),
    ("SELECT * FROM (VALUES (1)) v(x), LATERAL (SELECT 1 FROM (VALUES(2)) v(y) OFFSET v.x) q", "42703"),
    ("SELECT * FROM (VALUES (1)) v(x) FULL JOIN generate_series(1,v.x) q ON true", "42P10"),
    ("SELECT missing_receiver(x) FROM (SELECT generate_series(1,5) AS x) s ORDER BY x", "42883"),
    ("SELECT * FROM (SELECT 9 AS x,unnest(ARRAY[1,2]) u) s WHERE missing_receiver(x,u)", "42883"),
    ("EXPLAIN (COSTS OFF) SELECT * FROM (SELECT 9 AS x,unnest(ARRAY[1,2]) u) s WHERE missing_receiver(x,2)", "42883"),
    ("SELECT * FROM (VALUES (1,2)) v(x,x),LATERAL (SELECT v.x FROM (VALUES(2)) v(y)) q", "42702"),
    ("SELECT * FROM (VALUES (1,2)) v(x,x),LATERAL (SELECT x) q", "42702"),
    ("SELECT * FROM (VALUES(1)) v(x) RIGHT JOIN LATERAL (SELECT x+1) q ON true", "42P10"),
    ("SELECT * FROM (VALUES(1)) v(x) FULL JOIN LATERAL (VALUES (v.x)) q(x) ON true", "42P10"),
    ("SELECT * FROM (VALUES(1)) v(x) LEFT JOIN LATERAL (SELECT 1 FROM missing_lateral_source) q ON true", "42P01"),
    ("SELECT * FROM (VALUES(1)) v(x) LEFT JOIN LATERAL (SELECT * FROM missing_lateral_fn(x)) q ON true", "42883"),
]
SCOPED = [
    ("SELECT * FROM (VALUES(1)) v(x),LATERAL (SELECT SUM(x) FROM (VALUES(2)) a(z) GROUP BY z) q", "42803"),
    ("SELECT * FROM (VALUES(1)) v(x),LATERAL (SELECT 1 FROM (VALUES(2)) a(x) ORDER BY x LIMIT x) q", "42P10"),
    ("SELECT * FROM (VALUES(1)) v(x),LATERAL (SELECT * FROM (VALUES(2)) a(x) FULL JOIN generate_series(1,x) f ON true) q", "42P10"),
    ("SELECT * FROM (VALUES(1)) v(x),LATERAL (SELECT ROW(x)) q", "00000"),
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
    with connection(args) as pg, TemporaryDirectory(prefix="sqlean-lateral-") as tmp:
        with psycopg.connect(host=pg[pg.index("-h")+1], user=pg[pg.index("-U")+1], dbname="postgres",
                             autocommit=True, options="-c default_transaction_read_only=on") as conn:
            require(conn.info.server_version == 160015, "expected PostgreSQL 16.15")
            count = controls(args.binary, conn, Path(tmp) / "explicit.json")
    print(f"PASS: {count} lateral scope controls, Parse and Describe only")


if __name__ == "__main__":
    main()
