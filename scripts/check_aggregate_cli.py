#!/usr/bin/env python3
"""Compare the independent aggregate judgment with PostgreSQL 16 analysis, descriptors and actual rows."""
import argparse
from dataclasses import dataclass
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from check_assurance_cli import EXIT_CODES, ROOT, invoke
from check_postgresql_cli import connection, run, sql_literal
from check_postgresql_grammar_cli import require, strict_json

PROFILE = "sqlean-pg16-aggregate-v0.1"
# Only referenced application columns are needed in these schemas. Types and NOT NULL
# flags match the Temporal PostgreSQL schema and BenchBase TPC-C declarations.
TABLES = {
    "customer": [("c_custkey", "int", False), ("c_mktsegment", "char(10)", False)],
    "orders": [
        ("o_orderkey", "int", False),
        ("o_custkey", "int", False),
        ("o_orderdate", "date", False),
        ("o_shippriority", "int", False),
        ("o_orderpriority", "char(15)", False),
    ],
    "lineitem": [
        ("l_orderkey", "int", False),
        ("l_extendedprice", "numeric(15,2)", False),
        ("l_discount", "numeric(15,2)", False),
        ("l_shipmode", "char(10)", False),
        ("l_shipdate", "date", False),
        ("l_commitdate", "date", False),
        ("l_receiptdate", "date", False),
    ],
    "a": [
        ("id", "int", False),
        ("n", "numeric(8,2)", True),
        ("t", "varchar(20)", True),
        ("c", "char(4)", True),
        ("s", "smallint", True),
        ("b", "bigint", True),
        ("r", "real", True),
        ("d", "double precision", True),
        ("iv", "interval day to second(2)", True),
        ("tm", "time(2)", True),
        ("dt", "date", True),
        ("j", "json", True),
    ],
    "build_id_to_task_queue": [
        ("namespace_id", "bytea", False),
        ("build_id", "varchar(255)", False),
        ("task_queue_name", "varchar(255)", False),
    ],
    "order_line": [(n, "int", False) for n in ["ol_o_id", "ol_d_id", "ol_w_id", "ol_i_id"]]
    + [("ol_amount", "numeric(6,2)", False)],
    "stock": [(n, "int", False) for n in ["s_w_id", "s_i_id", "s_quantity"]],
}
SEED = [
    "INSERT INTO customer VALUES (1,'A');",
    "INSERT INTO orders VALUES (42,1,'2020-01-01',0,'2-HIGH');",
    "INSERT INTO lineitem VALUES (42,123.50,0.20,'A','2020-02-02','2020-02-03','2020-02-04');",
    "INSERT INTO a(id,n,t,c,s,b,r,d,iv,tm,dt) VALUES "
    "(1,2.50,'b','x',2,5,1,1,'2 days','10:00','2020-01-01'),"
    "(2,2.50,'a','y',4,7,2,2,'4 days','11:00','2020-01-02'),(3,NULL,NULL,NULL,NULL,NULL,NULL,NULL,NULL,NULL,NULL);",
    "INSERT INTO build_id_to_task_queue VALUES ('x','build','one'),('x','build','two'),('y','build','other');",
    "INSERT INTO order_line VALUES (2,1,1,7,4.25),(2,1,1,8,3.00);",
    "INSERT INTO stock VALUES (1,7,2),(1,8,12);",
]
# Exact native pg_type OIDs for the unmodified result types.
OIDS = {
    "bigint": 20,
    "int32": 23,
    "smallint": 21,
    "numeric": 1700,
    "real": 700,
    "double precision": 701,
    "text": 25,
    "bpchar": 1042,
    "interval": 1186,
    "date": 1082,
    "time": 1083,
}
DISPLAY = {"int32": "integer", "time": "time without time zone", "varchar(20)": "character varying(20)"}
DISPLAY["char(10)"] = "character(10)"
OIDS.update({"numeric(8,2)": 1700, "varchar(20)": 1043, "char(10)": 1042})
TYPMODS = {"numeric(8,2)": (8 << 16) + 2 + 4, "varchar(20)": 24}


def col(name, typ, coll=None, *, nullable=True):
    return (name, typ, nullable, coll)


def count_col(name="count"):
    return col(name, "bigint", nullable=False)


@dataclass(frozen=True)
class Case:
    sql: str
    cols: tuple = ()
    row: str | tuple[str, ...] | None = None
    status: str = "valid"
    sqlstate: str = "00000"
    params: str = ""
    args: str = ""
    depth: int = 1024
    ordered: bool = False
    stock: bool = False
    replay: bool = False


def app_query(source, suffix):
    rows = [
        json.loads(line)
        for line in (ROOT / "fixtures" / "external_postgresql" / (source + ".jsonl")).read_text().splitlines()
    ]
    matches = [r["sql"] for r in rows if r["id"].endswith(suffix)]
    require(len(matches) == 1, suffix)
    return matches[0]


def cases():
    return [
        *(Case(f"SELECT {fn}({arg}) FROM a", (col(fn, result),))
          for fn in ("var_pop", "var_samp", "variance", "stddev_pop", "stddev_samp", "stddev")
          for arg, result in (("s", "numeric"), ("id", "numeric"), ("b", "numeric"), ("n", "numeric"),
                              ("r", "double precision"), ("d", "double precision"))),
        Case("SELECT pg_catalog.var_samp(d) FROM a WHERE id = 1",
             (col("var_samp", "double precision"),), "[NULL]"),
        Case("SELECT stddev_pop(DISTINCT s) FILTER (WHERE id > 42) FROM a",
             (col("stddev_pop", "numeric"),), "[NULL]"),
        Case("SELECT count(*) * 2 + 1 AS n FROM a", (count_col("n"),), "7"),
        Case("SELECT sum(id) - count(*) FROM a", (col("?column?", "bigint"),), "3"),
        Case("SELECT 100.00 * sum(CASE WHEN id = 1 THEN n ELSE 0 END) / sum(n) AS pct FROM a",
             (col("pct","numeric"),)),
        Case("SELECT $1 * sum(n) AS total FROM a", (col("total","numeric"),), params="integer",args="3"),
        Case("SELECT sum(n) + count(*) FROM a WHERE false", (col("?column?","numeric"),), "[NULL]"),
        Case("SELECT count(*) FROM (SELECT id, count(*) FROM a GROUP BY id) child", (count_col(),), "3"),
        Case("SELECT c, count(*) FROM (SELECT id, count(*) FROM a GROUP BY id) child(k,c) GROUP BY c",
             (count_col("c"), count_col()), ("1|3",)),
        Case("SELECT sum(s) FROM (SELECT count(*) AS s WHERE false)", (col("sum","numeric"),), "0"),
        Case("SELECT id + sum(id) FROM a",status="invalid", replay=True,sqlstate="42803"),
        Case("SELECT sum(count(*)) FROM a",status="invalid", replay=True,sqlstate="42803"),
        Case("SELECT COUNT(*)", (count_col(),), "1"),
        Case(
            "SELECT COUNT(DISTINCT n) AS ct, sum(n), avg(n), min(t), max(c) FROM a",
            (
                count_col("ct"),
                col("sum", "numeric"),
                col("avg", "numeric"),
                col("min", "text", "C"),
                col("max", "bpchar", "default"),
            ),
        ),
        Case(
            "SELECT count(*),count(n),sum(DISTINCT n),min(n),max(b) FROM a",
            (
                count_col(),
                count_col(),
                col("sum", "numeric"),
                col("min", "numeric"),
                col("max", "bigint"),
            ),
            "3|2|2.50|2.50|7",
        ),
        Case(
            "SELECT count(*),sum(n),max(n) FROM a WHERE id>9",
            (count_col(), col("sum", "numeric"), col("max", "numeric")),
            "0|[NULL]|[NULL]",
        ),
        Case(
            "SELECT count(*) FILTER (WHERE n IS NULL), sum(id) FILTER (WHERE id<3) FROM a",
            (count_col(), col("sum", "bigint")),
            "1|3",
        ),
        Case(
            "SELECT sum(s),sum(b),sum(r),sum(d),avg(r),avg(d),avg(id),avg(b) FROM a",
            tuple(
                col(n, t)
                for n, t in [
                    ("sum", "bigint"),
                    ("sum", "numeric"),
                    ("sum", "real"),
                    ("sum", "double precision"),
                    ("avg", "double precision"),
                    ("avg", "double precision"),
                    ("avg", "numeric"),
                    ("avg", "numeric"),
                ]
            ),
        ),
        Case(
            "SELECT min(s),max(id),sum(iv),avg(iv),min(tm),max(dt) FROM a",
            tuple(
                col(n, t)
                for n, t in [
                    ("min", "smallint"),
                    ("max", "int32"),
                    ("sum", "interval"),
                    ("avg", "interval"),
                    ("min", "time"),
                    ("max", "date"),
                ]
            ),
        ),
        Case(
            "SELECT max('text'::name), count(j), count(DISTINCT id) FROM a",
            (col("max", "text", "C"), count_col(), count_col()),
        ),
        Case(
            "SELECT sum($1) FILTER (WHERE $2) FROM (SELECT $3 AS n) d WHERE $4",
            (col("sum", "bigint"),),
            "4",
            params="int,bool,int,bool",
            args="4,true,9,true",
        ),
        Case(
            app_query("temporal", ":countTaskQueuesByBuildIdQry"),
            (count_col(),),
            "2",
            params="bytea,varchar",
            args="'x'::bytea,'build'",
        ),
        Case(
            app_query("benchbase", ":delivSumOrderAmountSQL"),
            (col("ol_total", "numeric"),),
            "7.25",
            params="int,int,int",
            args="2,1,1",
        ),
        Case(
            app_query("benchbase", ":stockGetCountStockSQL"),
            (count_col("stock_count"),),
            "1",
            params="int,int,int,int,int,int",
            args="1,1,3,1,1,10",
        ),
        Case("SELECT sum(missing) FROM a", status="invalid", sqlstate="42703"),
        Case("SELECT count(*) FILTER (WHERE id) FROM a", status="invalid", sqlstate="42804"),
        Case("SELECT count(*) FILTER (WHERE count(*)>0) FROM a", status="invalid", replay=True, sqlstate="42803"),
        Case("SELECT count(*) FROM a WHERE count(*)>0", status="invalid", replay=True, sqlstate="42803"),
        Case("SELECT sum(count(*)) FROM a", status="invalid", replay=True, sqlstate="42803"),
        Case("SELECT count(DISTINCT j) FROM a", status="invalid", stock=True, replay=True, sqlstate="42883"),
        Case("SELECT min(true) FROM a", status="invalid", stock=True, replay=True, sqlstate="42883"),
        Case(
            "SELECT id,count(*) FROM a GROUP BY id",
            (col("id", "int32", nullable=False), count_col()),
            ("1|1", "2|1", "3|1"),
        ),
        Case(
            "SELECT t AS category, count(*) FILTER (WHERE n IS NOT NULL) AS cnt FROM a GROUP BY t",
            (col("category", "varchar(20)", "C"), count_col("cnt")),
            ("a|1", "b|1", "[NULL]|0"),
        ),
        Case(
            "SELECT n AS amount, sum(id) AS count FROM a GROUP BY n",
            (col("amount", "numeric(8,2)"), col("count", "bigint")),
            ("2.50|3", "[NULL]|3"),
        ),
        Case(
            "SELECT e.id AS n, count(*) cnt FROM a e GROUP BY e.id, e.id",
            (col("n", "int32", nullable=False), count_col("cnt")),
            ("1|1", "2|1", "3|1"),
        ),
        Case("SELECT t FROM a GROUP BY t", (col("t", "varchar(20)", "C"),), ("a", "b", "[NULL]")),
        Case("SELECT n AS id, count(*) FROM a GROUP BY id", status="invalid", replay=True, sqlstate="42803"),
        Case("SELECT t AS label,count(*) FROM a GROUP BY label", (col("label","varchar(20)","C"),count_col()), ("a|1","b|1","[NULL]|1"), replay=True),
        Case("SELECT t,count(*) FROM a GROUP BY 1", (col("t","varchar(20)","C"),count_col()), ("a|1","b|1","[NULL]|1"), replay=True),
        Case(
            "SELECT e.id,count(*) FROM a e JOIN a f ON e.id=f.id GROUP BY id",
            status="invalid", replay=True,
            sqlstate="42702",
        ),
        Case(
            "SELECT id,count(*) FROM a GROUP BY id HAVING count(*)>0",
            (col("id", "int32", nullable=False), count_col()),
            ("1|1", "2|1", "3|1"),
        ),
        Case(
            "SELECT n AS amount, count(*) AS c FROM a GROUP BY n ORDER BY c DESC NULLS FIRST, amount",
            (col("amount", "numeric(8,2)"), count_col("c")),
            ("2.50|2", "[NULL]|1"),
            ordered=True,
        ),
        Case(
            "SELECT e.id AS n, sum(s) FROM a e GROUP BY e.id ORDER BY e.id DESC LIMIT 2 OFFSET 1",
            (col("n", "int32", nullable=False), col("sum", "bigint")),
            ("2|4", "1|2"),
            ordered=True,
        ),
        Case(
            "SELECT id, count(*) FROM a GROUP BY id HAVING sum(id)>1 AND (count(*)=1 OR id>2) "
            "ORDER BY sum(id) DESC",
            (col("id", "int32", nullable=False), count_col()),
            ("3|1", "2|1"),
            ordered=True,
        ),
        Case("SELECT count(*) HAVING count(*)>2", (count_col(),), (), ordered=True),
        Case(
            "SELECT id, sum($1) FILTER (WHERE $2) AS n FROM a WHERE id >= $3 GROUP BY id "
            "HAVING sum(id)>$4 ORDER BY sum($5) DESC,1 DESC OFFSET $6 LIMIT $7",
            (col("id", "int32", nullable=False), col("n", "bigint")),
            ("2|1",),
            params="int,bool,int,int,int,int,int",
            args="1,true,1,0,7,1,1",
            ordered=True,
        ),
        Case("SELECT id AS k,count(*) FROM a GROUP BY id HAVING k>0", status="invalid", replay=True, sqlstate="42703"),
        Case(
            "SELECT id AS k,count(*) AS k FROM a GROUP BY id ORDER BY k",
            status="invalid", replay=True,
            sqlstate="42702",
        ),
        Case("SELECT count(*) FROM a ORDER BY sum(missing)", status="invalid", sqlstate="42703"),
        Case("SELECT count(*) FROM a ORDER BY 0", status="invalid", sqlstate="42P10"),
        Case("SELECT count(*) FROM a ORDER BY 1+1", (count_col(),), "3", replay=True),
        Case("SELECT count(*) FROM a HAVING true", (count_col(),), "3", replay=True),
        Case(
            app_query("benchbase", ":Q3:query_stmt"),
            (
                col("l_orderkey", "int32", nullable=False),
                col("revenue", "numeric"),
                col("o_orderdate", "date", nullable=False),
                col("o_shippriority", "int32", nullable=False),
            ),
            ("42|98.8000|2020-01-01|0",),
            params="char,date,date",
            args="'A','2020-02-01','2020-02-01'",
            ordered=True,
        ),
        Case(
            app_query("benchbase", ":Q12:query_stmt"),
            (
                col("l_shipmode", "char(10)", "default", nullable=False),
                col("high_line_count", "bigint"),
                col("low_line_count", "bigint"),
            ),
            ("A         |1|0",),
            params="char,char,date,date",
            args="'A','B','2020-01-01','2020-01-01'",
            ordered=True,
        ),
        Case("SELECT id,count(*) FROM a", status="invalid", replay=True, sqlstate="42803"),
        Case("SELECT sum(NULL)", status="invalid", stock=True, replay=True, sqlstate="42725"),
        Case("SELECT count(*) FROM a FOR UPDATE", status="invalid", replay=True, sqlstate="0A000"),
        Case("SELECT id AS k, count(*) FROM a GROUP BY ROLLUP(k)", (col("k","int32"), count_col()),
             ("1|1","2|1","3|1","[NULL]|3"), replay=True),
        Case("SELECT id AS k, count(*) FROM a GROUP BY 1 HAVING TRUE",
             (col("k","int32",nullable=False),count_col()), ("1|1","2|1","3|1"), replay=True),
        Case("SELECT count(*) FROM a HAVING false", (count_col(),), (), replay=True),
        Case("SELECT count(*) FROM a HAVING NULL", (count_col(),), (), replay=True),
        Case("SELECT count(*) FROM a ORDER BY 3*2 DESC", (count_col(),), "3", replay=True),
        Case("SELECT count(*) FROM a GROUP BY 1", status="invalid", sqlstate="42803", replay=True),
        Case("SELECT id,count(*) FROM a GROUP BY 2", status="invalid", sqlstate="42803", replay=True),
        Case("SELECT id,count(*) FROM a GROUP BY 3", status="invalid", sqlstate="42P10", replay=True),
        Case("SELECT count(*) FROM a GROUP BY 0", status="invalid", sqlstate="42P10", replay=True),
        Case("SELECT MAX(FALSE) FROM a", status="invalid", sqlstate="42883", stock=True, replay=True),
        Case("SELECT AVG(NULL)", status="invalid", sqlstate="42725", stock=True, replay=True),
        Case("SELECT count(*) FROM a FOR SHARE", status="invalid", sqlstate="0A000", replay=True),
        Case("SELECT count(*) FROM a", status="inconclusive", depth=0),
    ]


def schema_and_setup():
    catalog = []
    setup = []
    for name, cols in TABLES.items():
        table = {"name": name, "columns": [{"name": n, "type": t, "nullable": b} for n, t, b in cols]}
        if name == "a":
            table["columnCollations"] = [{"column": "t", "collation": "C"}]
        catalog.append(table)
        definitions = [
            n + " " + t + (' COLLATE "C"' if name == "a" and n == "t" else "") + ("" if b else " NOT NULL")
            for n, t, b in cols
        ]
        setup.append("CREATE TEMP TABLE " + name + "(" + ", ".join(definitions) + ");")
    return {"tables": catalog}, setup + SEED


def static(case, schema):
    args = ["--assurance", "contract", "--schema", str(schema), "--max-depth", str(case.depth)]
    if case.params:
        args += ["--param-types", case.params]
    result = invoke(args, stdin=case.sql)
    payload = strict_json(result.stdout)
    require(
        result.returncode == EXIT_CODES[case.status] and payload["status"] == case.status, (case.sql, payload)
    )
    if case.replay:
        canonical = invoke(["--postgres"], stdin=case.sql)
        require(canonical.returncode == 0 and canonical.stdout, case.sql)
        rendered = canonical.stdout.strip().removesuffix(";")
        for original in (case.sql, rendered):
            require(strict_json(invoke(args, stdin=original).stdout) == payload, (original, payload))
            checked = strict_json(invoke(["--assurance", "checked", *args[2:]], stdin=original).stdout)
            require(checked["status"] == ("checked" if case.status == "valid" else "rejected"), (original,checked))
            if case.status == "invalid":
                for doc in (checked,payload):
                    require(doc["diagnostic"]["code"] == "postgresql." + case.sqlstate, (original,doc))
            else:
                require(checked["outputColumns"] == payload["outputColumns"], (original,checked))
    if case.status != "valid":
        require(payload["evidence"] == "none" and "outputColumns" not in payload, payload)
        return [case.sql, rendered] if case.replay else [case.sql]
    require(
        payload["profile"] == PROFILE
        and payload["catalogUnchanged"] is True
        and payload["evidence"] == "declarative-derivation"
        and payload["typePrecision"] == "exact"
        and payload["outputColumns"] == [{"name": n, "type": t, "nullable": b} for n, t, b, _ in case.cols]
        and payload["outputCollations"] == [c for _, _, _, c in case.cols],
        (case.sql, payload),
    )
    canonical = invoke(["--postgres"], stdin=case.sql)
    require(canonical.returncode == 0 and canonical.stdout, case.sql)
    rendered = canonical.stdout.strip().removesuffix(";")
    require(strict_json(invoke(args, stdin=rendered).stdout) == payload, (rendered, payload))
    return [case.sql, rendered]


def native(psql, rows, setup):
    cmds = [
        "\\pset null '[NULL]'",
        *setup,
        "CREATE FUNCTION pg_temp.observe(q text) RETURNS text LANGUAGE plpgsql AS $$ BEGIN EXECUTE q; "
        "RETURN '00000'; EXCEPTION WHEN OTHERS THEN RETURN SQLSTATE; END $$;",
    ]
    expected = []
    for i, (case, forms) in enumerate(rows):
        for form in forms:
            sql = form.strip().removesuffix(";")
            prepare = "PREPARE agg" + ("(" + case.params + ")" if case.params else "") + " AS " + sql
            cmds += ["\\echo aggregate-" + str(i), "SELECT pg_temp.observe(" + sql_literal(prepare) + ");"]
            expected += ["aggregate-" + str(i), case.sqlstate]
            if case.sqlstate != "00000":
                continue
            if case.status == "valid":
                execute = "EXECUTE agg" + ("(" + case.args + ")" if case.params else "")
                cmds += [execute, "\\gdesc"]
                expected.extend(n + "|" + DISPLAY.get(t, t) for n, t, _, _ in case.cols)
                if case.row is not None:
                    if isinstance(case.row, tuple):
                        if case.ordered:
                            cmds.append(execute + ";")
                        else:
                            cmds.append("SELECT * FROM (" + sql + ") observed ORDER BY 1 NULLS LAST;")
                        expected.extend(case.row)
                    else:
                        cmds.append(execute + ";")
                        expected.append(case.row)
                if not case.params:
                    names = ",".join("c" + str(j) for j in range(len(case.cols)))
                    cmds += [
                        "CREATE TEMP VIEW agg_view(" + names + ") AS " + sql + ";",
                        "SELECT a.atttypid,a.atttypmod,coalesce(c.collname,'-') FROM pg_attribute a "
                        "LEFT JOIN pg_collation c ON c.oid=a.attcollation WHERE attrelid='agg_view'::regclass "
                        "AND attnum>0 ORDER BY attnum;",
                        "DROP VIEW agg_view;",
                    ]
                    expected.extend(f"{OIDS[t]}|{TYPMODS.get(t,-1)}|{c or '-'}" for _, t, _, c in case.cols)
            cmds.append("DEALLOCATE agg;")
    actual = run([*psql, "-XqAt", "-v", "ON_ERROR_STOP=1"], input="\n".join(cmds)).stdout.splitlines()
    for i, want in enumerate(expected):
        if [want] != actual[i : i + 1]:
            tag = next(x for x in reversed(expected[: i + 1]) if x.startswith("aggregate-"))
            raise AssertionError((tag, rows[int(tag.split("-")[1])][0].sql, want, actual[i : i + 1]))
    require(len(actual) == len(expected), "extra native aggregate output")


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--local-bin", required=True)
    args = ap.parse_args()
    catalog, setup = schema_and_setup()
    with TemporaryDirectory() as tmp, connection(args) as psql:
        version = run([*psql, "-XAtc", "SHOW server_version_num"]).stdout.strip()
        require(160000 <= int(version) < 170000, version)
        schema = Path(tmp) / "aggregate.json"
        schema.write_text(json.dumps(catalog))
        stock = Path(tmp) / "stock.json"
        stock.write_text(json.dumps(catalog | {"routineRegistry":{"definitions":[], "searchPath":["public"]}}))
        rows = [(case, static(case, stock if case.stock else schema)) for case in cases()]
        for case in cases():
            if case.stock:
                guard = strict_json(invoke(["--assurance", "contract", "--schema", str(schema)], stdin=case.sql).stdout)
                require(guard["status"] == "unsupported", (case,guard))
        for t in catalog["tables"]:
            if t["name"] == "a":
                t["primaryKey"] = ["id"]
        schema.write_text(json.dumps(catalog))
        prior = "SELECT n AS id, count(*) FROM a GROUP BY id"
        guard = strict_json(invoke(["--assurance", "contract", "--schema", str(schema)], stdin=prior).stdout)
        require(guard["status"] == "unsupported", guard)
        native(psql, rows, setup)
    print(
        f"PASS: {len(rows)} aggregate and GROUP BY cases including five application sources, "
        f"{sum(len(forms) for _,forms in rows)} native SQLSTATEs; PostgreSQL {version}"
    )


if __name__ == "__main__":
    main()
