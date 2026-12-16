#!/usr/bin/env python3
"""Compare PostgreSQL remainder overloads, precedence, rendering and descriptors with PG16."""
import argparse
import json
import sqlite3

from check_assurance_cli import EXIT_CODES, invoke
from check_create_schema_cli import canonical, native
from check_pg_system_catalog_cli import describe
from check_postgresql_cli import connection

TYPES = [("smallint", "smallint"), ("integer", "int32"), ("bigint", "bigint"),
         ("numeric(8,2)", "numeric"), ("real", None), ("double precision", None)]


def check(expr, status, label=None, nullable=False, params=None):
    flags = ["--assurance", "contract"]
    if params:
        flags += ["--param-types", params]
    sql = f"SELECT {expr} AS r"
    result = invoke(flags, stdin=sql)
    report = json.loads(result.stdout)
    assert (result.returncode, report["status"]) == (EXIT_CODES[status], status), (sql, report)
    if status == "valid":
        assert report["outputColumns"] == [{"name": "r", "type": label, "nullable": nullable}], (sql, report)
        assert report["outputCollations"] == [None], (sql, report)
    return sql


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--local-bin", required=True)
    args = parser.parse_args()
    with connection(args) as conn:
        psql = [*conn, "-XqAt", "-v", "ON_ERROR_STOP=1"]
        # PostgreSQL implements exactly four pg_catalog pairs; mixed arguments
        # must therefore reproduce native widening/candidate selection.
        assert native(psql, """SELECT array_agg(oprleft::regtype::text ORDER BY oprleft::regtype::text)
          FROM pg_operator WHERE oprname='%' AND oprnamespace='pg_catalog'::regnamespace
          AND oprleft=oprright AND oprresult=oprleft""") == "{bigint,integer,numeric,smallint}"
        for i, (lhs, left_type) in enumerate(TYPES):
            for j, (rhs, right_type) in enumerate(TYPES):
                expr = f"CAST(17 AS {lhs}) % CAST(5 AS {rhs})"
                if left_type is None or right_type is None:
                    sql = check(expr, "invalid")
                    describe(psql, sql, [], [], "42883")
                else:
                    label = TYPES[max(i, j)][1]
                    sql = check(expr, "valid", label)
                    for query in (sql, canonical(sql)):
                        describe(psql, query, [], [("r", label)])
                        assert native(psql, f"SELECT r = 2 FROM ({query.rstrip(';')}) AS q") == "t"
        for expr in ("NULL % 7", "7 % NULL", "NULL::bigint % 2"):
            label = "bigint" if "bigint" in expr else "int32"
            sql = check(expr, "valid", label, True)
            describe(psql, sql, [], [("r", label)])
            assert native(psql, f"SELECT r IS NULL FROM ({sql}) s") == "t"
        sql = check("$1::bigint % $2::integer", "valid", "bigint", True, "bigint?,int")
        describe(psql, sql, ["bigint", "integer"], [("r", "bigint")])
        for expr in ("'7' % 2", "7 % '2'"):
            sql = check(expr, "valid", "int32")
            for query in (sql, canonical(sql)):
                describe(psql, query, [], [("r", "int32")])
                assert native(psql, query) == "1"
        for expr, state in [("NULL % NULL", "42725"), ("true % 2", "42883")]:
            describe(psql, check(expr, "invalid"), [], [], state)
        describe(psql, check("'bad' % 2", "invalid"), [], [], "22P02")
        sql = check("7 % 0", "valid", "int32")
        describe(psql, sql, [], [("r", "int32")])
        native(psql, sql, "22012")
        # Integer precedence and signs coincide for the cross-dialect examples.
        with sqlite3.connect(":memory:") as sqlite:
            for expr, value in [("20 % 6 * 2", 4), ("20 % (6 * 2)", 8),
                                ("21 - 20 % 6", 19), ("-7 % 3", -1), ("7 % -3", 1)]:
                sql = check(expr, "valid", "int32")
                assert native(psql, sql) == native(psql, canonical(sql)) == str(value)
                for dialect in ("postgres", "sqlite"):
                    result = invoke(["--render-assurance", dialect], stdin=sql)
                    report = json.loads(result.stdout)
                    assert result.returncode == 0 and report["status"] == "rendered", (sql, report)
                    assert sqlite.execute(report["sql"]).fetchone() == (value,)
    print("PASS: 36 PostgreSQL operator type pairs, NULL and parameter typing, runtime division by zero, five cross-dialect precedence cases")


if __name__ == "__main__":
    main()
