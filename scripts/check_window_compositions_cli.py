#!/usr/bin/env python3
"""PostgreSQL 16.15 window expressions, keys, SQL-body bindings and stored descriptors."""
import argparse
import hashlib
import json
from copy import deepcopy
from pathlib import Path
from tempfile import TemporaryDirectory

from check_assurance_cli import EXIT_CODES, ROOT, invoke
from check_create_schema_cli import canonical
from check_initial_database_transitions_cli import local_cluster
from check_initial_routine_options_cli import fingerprint
from check_postgresql_grammar_cli import require
from check_window_cli import CATALOG, PROFILE, SETUP

# Stock PG16 SELECT definitions. Verify file bytes before selecting the reviewed ranges.
WINDOW_SOURCE = "3162a5b338f09f991625ea800fd1998eed25b038ef1a8fb7e1a0ba980d356b95"
WINDOW_RANGES = ((24,24),(57,57),(59,59),(65,65),(66,66),(72,72),(73,73),(80,82),(84,85),(92,94),(97,104),(132,138))


def regression_queries():
    source = ROOT / "fixtures/statement_families/sources/postgres/src/test/regress/sql/window.sql"
    contents = source.read_bytes()
    require(hashlib.sha256(contents).hexdigest() == WINDOW_SOURCE, "unexpected window regression input")
    lines = contents.decode("utf-8").splitlines(keepends=True)
    return ["".join(lines[lo-1:hi]).strip() for lo,hi in WINDOW_RANGES]


def table(name, fields):
    return {"name": name, "schema": "win", "exposeUnqualified": True,
            "columns": [{"name": k,"type": t,"nullable": True} for k,t in fields.items()]}


UPSTREAM = {"tables": [
    table("tenk1", dict.fromkeys(["ten","two","four","unique2","hundred"],"integer")),
    table("empsalary", {"depname":"varchar","empno":"bigint","salary":"integer","enroll_date":"date"}),
]}

UPSTREAM_SETUP = [
    "CREATE TABLE tenk1(ten int, two int, four int, unique2 int, hundred int);",
    "INSERT INTO tenk1 SELECT i,i%2,i%4,i,i*10 FROM generate_series(1,12) AS i;",
    "CREATE TABLE empsalary(depname varchar, empno bigint, salary int, enroll_date date);",
    "INSERT INTO empsalary VALUES ('a',1,10,'2007-01-01'),('a',2,20,'2009-01-01'),('b',3,40,'2006-01-01');",
]


# SQL, expected analysis error, nullability for all columns, execution error.
# Stored names, type modifiers, collations and observed rows come from the server.
SELECTS = [
    ("SELECT CASE WHEN id>2 THEN row_number() OVER (ORDER BY id) ELSE 0 END AS n FROM events",
     None, [False], None),
    ("SELECT CASE WHEN id>2 THEN row_number() OVER (ORDER BY id) ELSE 0 END FROM events",
     None, [False], None),
    ("SELECT CASE WHEN id>2 THEN row_number() OVER (ORDER BY id) END AS n FROM events",
     None, [True], None),
    ("SELECT CASE WHEN id>2 THEN row_number() OVER (ORDER BY id) ELSE NULL END AS n FROM events",
     None, [True], None),
    ("SELECT CASE WHEN id<=2 THEN 0 ELSE row_number() OVER (ORDER BY id) END AS n FROM events",
     None, [False], None),
    ("SELECT CASE WHEN id<=2 THEN 0 ELSE rank() OVER (ORDER BY id) END FROM events",
     None, [False], None),
    ("SELECT CASE WHEN id>2 THEN row_number() OVER (ORDER BY id) ELSE score END AS n FROM events",
     None, [True], None),
    ("SELECT CASE WHEN id>2 THEN rank() OVER (PARTITION BY team ORDER BY id) ELSE dense_rank() OVER (ORDER BY score) END AS n FROM events",
     None, [False], None),
    ("SELECT CASE WHEN id>2 THEN percent_rank() OVER (ORDER BY id) ELSE 0 END AS n FROM events",
     None, [False], None),
    ("SELECT CASE WHEN id=1 THEN 0 WHEN id<4 THEN rank() OVER (ORDER BY id DESC) ELSE row_number() OVER (ORDER BY id) END AS n FROM events",
     None, [False], None),
    ("SELECT CASE WHEN id>2 THEN rank() OVER (ORDER BY id) ELSE '3' END AS n FROM events",
     None, [False], None),
    ("SELECT CASE WHEN id>2 THEN rank() OVER (ORDER BY id) ELSE 'invalid' END AS n FROM events",
     '22P02', [], None),
    ("SELECT CASE WHEN id>2 THEN sum(score) OVER (ORDER BY id ROWS 1 PRECEDING) ELSE 0 END AS n FROM events",
     None, [True], None),
    ("SELECT CASE WHEN id>2 THEN sum(score) OVER (ORDER BY id) ELSE 0::numeric END AS n FROM events",
     None, [True], None),
    ("SELECT CASE WHEN id>2 THEN row_number() OVER (ORDER BY id) ELSE true END AS n FROM events",
     '42804', [], None),
    ("SELECT CASE WHEN id THEN row_number() OVER (ORDER BY id) ELSE 0 END AS n FROM events",
     '42804', [], None),
    ("SELECT CASE WHEN true THEN row_number() OVER (ORDER BY id) ELSE 1.2 END AS n FROM events",
     None, [False], None),
    ("SELECT CASE WHEN id=2 THEN row_number() OVER () ELSE id END FROM events",
     None, [False], None),
    ("SELECT row_number() OVER (PARTITION BY e.team ORDER BY e.id), rank() OVER(ORDER BY id) FROM events e GROUP BY team, id ORDER BY 1",
     None, [False, False], None),
    ("SELECT rank() OVER (ORDER BY e.team) FROM events e GROUP BY team ORDER BY 1",
     None, [False], None),
    ("SELECT row_number() OVER (ORDER BY score) FROM events GROUP BY team ORDER BY 2",
     '42P10', [], None),
    ("SELECT row_number() OVER (ORDER BY ja) FROM events",
     '42883', [], None),
    ("SELECT rank() OVER (PARTITION BY ja) FROM events",
     '42883', [], None),
    ("SELECT rank() OVER (ORDER BY team, ja) FROM events",
     '42883', [], None),
    ("SELECT row_number() OVER (PARTITION BY team ORDER BY ja) FROM events",
     '42883', [], None),
    ("SELECT dense_rank() OVER (ORDER BY ja) FROM events",
     '42883', [], None),
    ("SELECT row_number() OVER (ORDER BY ja) FROM events WHERE missing",
     '42703', [], None),
    ("SELECT CASE WHEN row_number() OVER (ORDER BY id)=1 THEN id END AS n FROM events",
     None, [True], None),
    ("SELECT CASE WHEN avg(score) OVER (PARTITION BY team)<score THEN 200 END AS n FROM events",
     None, [True], None),
    ("SELECT CASE WHEN avg(score) OVER (PARTITION BY team)<score THEN sum(id) OVER (ORDER BY id) ELSE 1 END AS n FROM events",
     None, [True], None),
    ("SELECT CASE WHEN row_number() OVER () THEN id END AS n FROM events",
     '42804', [], None),
    ("SELECT CASE WHEN coalesce(score,0)=0 THEN rank() OVER (ORDER BY id) END AS n FROM events",
     None, [True], None),
    ("SELECT COALESCE(sum(score) OVER (ORDER BY id ROWS CURRENT ROW),0) AS n FROM events",
     None, [False], None),
    ("SELECT COALESCE(sum(score) OVER (ORDER BY id ROWS CURRENT ROW),row_number() OVER (ORDER BY id),0) AS n FROM events",
     None, [False], None),
    ("SELECT COALESCE(sum(score) OVER (ORDER BY id ROWS CURRENT ROW),true) AS n FROM events",
     '42804', [], None),
    ("SELECT COALESCE(min(score) OVER (ORDER BY id),'not-an-int') AS n FROM events",
     '22P02', [], None),
    ("SELECT COALESCE(min(score) OVER (ORDER BY id),'5') AS n FROM events",
     None, [False], None),
    ("SELECT row_number() OVER (ORDER BY id) + rank() OVER (ORDER BY id) AS n FROM events",
     None, [False], None),
    ("SELECT row_number() OVER (ORDER BY id) > 1 AS n FROM events",
     None, [False], None),
    ("SELECT pg_catalog.row_number() OVER (ORDER BY id)::int AS n FROM events",
     None, [False], None),
    ("SELECT ntile(0) OVER (ORDER BY id) AS n FROM events",
     None, [False], '22014'),
    ("SELECT nth_value(id,0) OVER (ORDER BY id) AS n FROM events",
     None, [True], '22016'),
    ("SELECT nth_value(team,1) OVER (ORDER BY id) AS n FROM events",
     None, [True], None),
    ("SELECT lag(id, 1, NULL) OVER (ORDER BY id) AS n FROM events",
     None, [True], None),
    ("SELECT lead(id,1,0::bigint) OVER (ORDER BY id) AS n FROM events",
     None, [True], None),
    ("SELECT row_number() OVER (ORDER BY id) AS n FROM events ORDER BY n DESC LIMIT 2 OFFSET 1",
     None, [False], None),
    ("SELECT * FROM (SELECT id, row_number() OVER (ORDER BY id) AS n FROM events) AS src WHERE n>2",
     None, [False, False], None),
    ("SELECT rank() OVER (ORDER BY n) AS rn FROM (SELECT row_number() OVER (ORDER BY id) AS n FROM events) AS s",
     None, [False], None),
    ("SELECT e.id, row_number() OVER (ORDER BY e.id) AS n FROM events AS e ORDER BY id",
     None, [False, False], None),
    ("SELECT NTILE(10) OVER w AS t FROM events WINDOW w AS (ORDER BY id)",
     None, [False], None),
    ("SELECT nth_value('unknown',2) OVER (ORDER BY id) AS n FROM events",
     '42804', [], None),
    ("SELECT nth_value(score,NULL) OVER (ORDER BY id) AS n FROM events",
     None, [True], None),
    ("SELECT ntile(1::bigint) OVER (ORDER BY id) AS n FROM events",
     '42883', [], None),
    ("SELECT ntile('evil') OVER (ORDER BY id) AS n FROM events",
     '22P02', [], None),
    ("SELECT lead(id,1,0.1) OVER w AS n FROM events WINDOW w AS (ORDER BY id)",
     None, [True], None),
    ("SELECT lag(team,1,team) OVER w AS n FROM events WINDOW w AS (ORDER BY id)",
     None, [True], None),
    ("SELECT lag(score,NULL,1) OVER w AS n FROM events WINDOW w AS (ORDER BY id)",
     None, [True], None),
    ("SELECT ntile(2) OVER w AS t FROM events WINDOW w AS (ORDER BY id ROWS 1 PRECEDING)",
     None, [False], None),
    ("SELECT nth_value(team,2) OVER w AS a FROM events WINDOW w AS (ORDER BY id ROWS 1 PRECEDING)",
     None, [True], None),
    ("SELECT CASE WHEN id=2 THEN sum(score) OVER (ORDER BY id) ELSE 1 END FROM events",
     None, [True], None),
    ("SELECT CASE WHEN id>0 THEN sum(score) OVER () ELSE min(id) OVER () END FROM events",
     None, [True], None),
    ("SELECT lag(id,1,true) OVER (ORDER BY id) FROM events",
     '42883', [], None),
    ("SELECT ntile(NULL) OVER () AS e",
     None, [True], None),
    ("SELECT row_number() OVER ()::varchar(5) AS label FROM events",
     None, [False], None),
    ("SELECT sum(score) OVER ()::numeric(7,1) AS n FROM events",
     None, [True], None),
    ("SELECT COALESCE(row_number() OVER (),sum(score) OVER ()) FROM events",
     None, [False], None),
    ("SELECT ntile('2') OVER (ORDER BY id) AS n FROM events",
     None, [False], None),
    ("SELECT ntile('12345678901234') OVER (ORDER BY id) AS n FROM events",
     '22003', [], None),
    ("SELECT nth_value(NULL,1) OVER () AS n",
     '42804', [], None),
    ("SELECT lead(true,1,0) OVER () AS n",
     '42883', [], None),
]
# SQL, reviewed call, declared output, static error or ordered values.
ROUTINES = [
    ("CREATE FUNCTION fn(cutoff integer) RETURNS SETOF bigint LANGUAGE SQL AS $$SELECT CASE WHEN id>cutoff THEN row_number() OVER (ORDER BY id) ELSE 0 END FROM events$$",
     'fn(2)', 'SETOF bigint', [0, 0, 3, 4, 5]),
    ("CREATE FUNCTION rn() RETURNS SETOF bigint LANGUAGE SQL AS $$SELECT row_number() OVER (ORDER BY id) FROM events$$",
     'rn()', 'SETOF bigint', [1, 2, 3, 4, 5]),
    ("CREATE FUNCTION f2(id integer) RETURNS SETOF bigint LANGUAGE SQL AS $$SELECT CASE WHEN id>f2.id THEN row_number() OVER (ORDER BY id) ELSE 0 END FROM events$$",
     'f2(2)', 'SETOF bigint', [0, 0, 3, 4, 5]),
    ("CREATE FUNCTION f3(cutoff integer) RETURNS SETOF bigint LANGUAGE SQL AS $$SELECT CASE WHEN id>cutoff THEN sum(score) OVER (ORDER BY id ROWS cutoff PRECEDING) ELSE 0 END FROM events$$",
     'f3(2)', 'SETOF bigint', [0, 0, 9, 9, 14]),
    ("CREATE FUNCTION f4(cutoff integer) RETURNS SETOF bigint LANGUAGE SQL AS $$SELECT CASE WHEN id>cutoff THEN sum(score) OVER (ORDER BY id ROWS id PRECEDING) ELSE 0 END FROM events$$",
     'f4(2)', 'SETOF bigint', '42P10'),
    ("CREATE FUNCTION f5(cutoff integer) RETURNS SETOF bigint LANGUAGE SQL AS $$SELECT CASE WHEN id>cutoff THEN rank() OVER (PARTITION BY team ORDER BY id) ELSE 0 END FROM events$$",
     'f5(2)', 'SETOF bigint', [0, 0, 1, 2, 3]),
    ("CREATE FUNCTION f6(integer) RETURNS SETOF bigint LANGUAGE SQL AS $$SELECT CASE WHEN id>$1 THEN row_number() OVER (ORDER BY id) ELSE 0 END FROM events$$",
     'f6(2)', 'SETOF bigint', [0, 0, 3, 4, 5]),
    ("CREATE FUNCTION rank_one() RETURNS SETOF integer LANGUAGE SQL AS $$SELECT CASE WHEN row_number() OVER (ORDER BY id)=1 THEN id END FROM events$$",
     'rank_one()', 'SETOF integer', [1, None, None, None, None]),
    ("CREATE FUNCTION rank_sum(integer) RETURNS SETOF bigint LANGUAGE SQL AS $$SELECT COALESCE(sum(score) OVER (ORDER BY id ROWS CURRENT ROW),$1) FROM events$$",
     'rank_sum(6)', 'SETOF bigint', [2, 6, 6, 7, 7]),
    ("CREATE FUNCTION rank_test(x integer) RETURNS SETOF bigint LANGUAGE SQL BEGIN ATOMIC SELECT row_number() OVER (ORDER BY id) + x FROM events; END",
     'rank_test(3)', 'SETOF bigint', [4, 5, 6, 7, 8]),
    ("CREATE FUNCTION rank_tiles(buckets integer) RETURNS SETOF integer LANGUAGE SQL AS $$SELECT ntile(buckets) OVER (ORDER BY id) FROM events$$",
     'rank_tiles(2)', 'SETOF integer', [1, 1, 1, 2, 2]),
    ("CREATE FUNCTION rank_shift(fill integer) RETURNS SETOF integer LANGUAGE SQL AS $$SELECT lag(id,1,fill) OVER (ORDER BY id) FROM events$$",
     'rank_shift(8)', 'SETOF integer', [1, 2, 3, 4, 8]),
    ("CREATE FUNCTION rank_pick(pos integer) RETURNS SETOF text LANGUAGE SQL AS $$SELECT nth_value(team,pos) OVER (ORDER BY id) FROM events$$",
     'rank_pick(1)', 'SETOF text', ['a', 'a', 'a', 'a', 'a']),
    ("CREATE FUNCTION f() RETURNS SETOF bigint LANGUAGE SQL AS $$ UPDATE events SET score=0 RETURNING rank() OVER (ORDER BY id) $$",
     None, None, '42P20'),
    ("CREATE FUNCTION f() RETURNS SETOF bigint LANGUAGE SQL AS $$ UPDATE events SET score=0 RETURNING row_number() OVER () $$",
     None, None, '42P20'),
    ("CREATE FUNCTION f() RETURNS SETOF bigint LANGUAGE SQL AS $$ UPDATE events SET score=0 RETURNING sum(id) OVER () $$",
     None, None, '42P20'),
    ("CREATE FUNCTION f() RETURNS SETOF bigint LANGUAGE SQL AS $$ UPDATE events SET score=0 RETURNING CASE WHEN id>0 THEN rank() OVER () ELSE 1 END $$",
     None, None, '42P20'),
    ("CREATE FUNCTION f() RETURNS SETOF int LANGUAGE SQL AS $$ UPDATE events SET score=0 RETURNING ntile(2) OVER () $$",
     None, None, '42P20'),
    ("CREATE FUNCTION f() RETURNS SETOF bigint LANGUAGE SQL AS $$ DELETE FROM events RETURNING rank() OVER (ORDER BY id) $$",
     None, None, '42P20'),
    ("CREATE FUNCTION f() RETURNS SETOF bigint LANGUAGE SQL AS $$ DELETE FROM events RETURNING row_number() OVER () $$",
     None, None, '42P20'),
    ("CREATE FUNCTION f() RETURNS SETOF bigint LANGUAGE SQL AS $$ DELETE FROM events RETURNING sum(id) OVER () $$",
     None, None, '42P20'),
    ("CREATE FUNCTION f() RETURNS SETOF bigint LANGUAGE SQL AS $$ DELETE FROM events RETURNING CASE WHEN id>0 THEN rank() OVER () ELSE 1 END $$",
     None, None, '42P20'),
    ("CREATE FUNCTION f() RETURNS SETOF int LANGUAGE SQL AS $$ DELETE FROM events RETURNING ntile(2) OVER () $$",
     None, None, '42P20'),
    ("CREATE FUNCTION f() RETURNS SETOF bigint LANGUAGE SQL AS $$ INSERT INTO events(id) VALUES (1) RETURNING rank() OVER (ORDER BY id) $$",
     None, None, '42P20'),
    ("CREATE FUNCTION f() RETURNS SETOF bigint LANGUAGE SQL AS $$ INSERT INTO events(id) VALUES (1) RETURNING row_number() OVER () $$",
     None, None, '42P20'),
    ("CREATE FUNCTION f() RETURNS SETOF bigint LANGUAGE SQL AS $$ INSERT INTO events(id) VALUES (1) RETURNING sum(id) OVER () $$",
     None, None, '42P20'),
    ("CREATE FUNCTION f() RETURNS SETOF bigint LANGUAGE SQL AS $$ INSERT INTO events(id) VALUES (1) RETURNING CASE WHEN id>0 THEN rank() OVER () ELSE 1 END $$",
     None, None, '42P20'),
    ("CREATE FUNCTION f() RETURNS SETOF int LANGUAGE SQL AS $$ INSERT INTO events(id) VALUES (1) RETURNING ntile(2) OVER () $$",
     None, None, '42P20'),
    ("CREATE FUNCTION f(x int) RETURNS SETOF bigint LANGUAGE SQL AS $$ UPDATE events SET score=0 RETURNING CASE WHEN id>x THEN rank() OVER () ELSE 1 END $$",
     None, None, '42P20'),
    ("CREATE FUNCTION f(x int) RETURNS SETOF bigint LANGUAGE SQL AS $$ DELETE FROM events RETURNING CASE WHEN id>x THEN rank() OVER () ELSE 1 END $$",
     None, None, '42P20'),
    ("CREATE FUNCTION f(x int) RETURNS SETOF bigint LANGUAGE SQL AS $$ INSERT INTO events(id) VALUES (1) RETURNING CASE WHEN id>x THEN rank() OVER () ELSE 1 END $$",
     None, None, '42P20'),
]
# SQL, expected nullability for the stock corpus.
NULLABLE = [
    [True]*4,
    [False,True,True], [True]*3, [True]*3, [True]*3, [True]*3, [True]*3,
    [True]*3, [True]*3, [True], [True,False,True], [True]*7,
]

BY_TEAM = "SELECT row_number() OVER (ORDER BY score) FROM events GROUP BY team"
BY_ID = "SELECT row_number() OVER (ORDER BY score) FROM events GROUP BY id"
KEYS = [
    (BY_TEAM, [], None, "", "42803"),
    (BY_ID, [], None, "", "42803"),
    (BY_ID, ["id"], False, "PRIMARY KEY(id)", None),
    (BY_ID, ["id"], True, "PRIMARY KEY(id) DEFERRABLE", "42803"),
    (BY_ID, ["id","team"], False, "PRIMARY KEY(id,team)", "42803"),
    (BY_ID, [], None, "UNIQUE(id)", "42803"),
    (BY_TEAM, ["id"], False, "PRIMARY KEY(id)", "42803"),
    ("SELECT rank() OVER (PARTITION BY team) FROM events GROUP BY score", [], None, "", "42803"),
    ("SELECT rank() OVER (ORDER BY score), dense_rank() OVER (PARTITION BY team) FROM events GROUP BY team ORDER BY 1",
     [], None, "", "42803"),
]

# Protect the private server from executing unexpected parser output.
REVIEWED = "7d9714d34416a1b3622761f96c3b973d6f884b0418626f3613790327e96b3a23"


def pairs():
    definitions = regression_queries() + [r[0] for r in SELECTS + ROUTINES + KEYS]
    values = {sql: (sql, canonical(sql)) for sql in dict.fromkeys(definitions)}
    require(fingerprint(list(values.values())) == REVIEWED, "review the window statement pairs")
    return values


def report(path, sql, error=None, profile=PROFILE):
    reports = []
    for tier in ("contract","checked"):
        failed = "invalid" if tier == "contract" else "rejected"
        good = "valid" if tier == "contract" else "checked"
        want = "unsupported" if error == "outside" else failed if error else good
        r = invoke(["--assurance", tier, "--schema", str(path)], stdin=sql)
        out = json.loads(r.stdout)
        require(r.returncode == EXIT_CODES[want] and out["status"] == want, (sql, tier, out))
        require(out["profile"] == profile, (sql,tier,out))
        if error:
            require("outputColumns" not in out and out["evidence"] == "none", (sql,out))
            if error != "outside":
                require(out["diagnostic"]["code"] == "postgresql." + error, (sql,out))
        else:
            require(out["evidence"] == ("declarative-derivation" if tier == "contract" else "checker-acceptance"),
                    (sql,out))
        reports.append(out)
    if not error:
        require(reports[0]["outputColumns"] == reports[1]["outputColumns"], (sql,reports))
    return reports[0]


def descriptor(conn):
    return conn.execute("""
        SELECT attname, format_type(atttypid,atttypmod),
          (SELECT collname FROM pg_collation WHERE oid=attcollation)
        FROM pg_attribute WHERE attrelid='pg_temp.inspected'::regclass AND attnum>0
        ORDER BY attnum""").fetchall()


def selection(conn, sql, analysis_error, execution_error):
    import psycopg
    with conn.transaction(force_rollback=True):
        try:
            conn.execute("CREATE TEMP VIEW inspected AS " + sql, prepare=False)
        except psycopg.Error as exc:
            require(exc.sqlstate == analysis_error, (sql,exc))
            return None, None
        require(analysis_error is None, (sql,analysis_error))
        cols = descriptor(conn)
        try:
            rows = conn.execute("SELECT * FROM inspected ORDER BY 1").fetchall()
        except psycopg.Error as exc:
            require(exc.sqlstate == execution_error, (sql,exc))
            return cols, None
        require(execution_error is None, (sql,execution_error))
        return cols, sorted(rows, key=repr)


def compare(conn, path, pair, error, nullable, execution=None, key=False):
    results = []
    reports = []
    for sql in pair:
        cols, rows = selection(conn, sql, error, execution)
        out = report(path, sql, error)
        if key:
            require(out["externalConditions"], out)
            if error:
                require(out["refutation"] == "window-grouping", out)
        if cols:
            aliases = {"integer":"int32", "boolean":"bool", "character varying":"varchar"}
            require(out["outputColumns"] == [
                dict(name=n, type=aliases.get(t,t.replace("character varying","varchar")), nullable=b)
                for (n,t,_),b in zip(cols,nullable,strict=True)
            ], (sql,cols,out))
            require(out["outputCollations"] == [c for _,_,c in cols], (sql,cols,out))
        results.append((cols,rows))
        reports.append(out)
    require(results[0] == results[1] and reports[0] == reports[1], (pair,results,reports))


def routines(conn, path, texts):
    import psycopg
    for source, call, result, rows in ROUTINES:
        state = rows if isinstance(rows,str) else None
        for sql in texts[source]:
            report(path, sql, state, "sqlean-pg16-routine-body-v0.1")
            with conn.transaction(force_rollback=True):
                try:
                    conn.execute(sql, prepare=False)
                except psycopg.Error as exc:
                    require(exc.sqlstate == state, (sql, exc))
                    continue
                require(state is None, sql)
                info = conn.execute("SELECT pg_get_function_result(oid) FROM pg_proc "
                                    "WHERE pronamespace='win'::regnamespace").fetchall()
                require(info == [(result,)], (sql,info))
                got = conn.execute("SELECT * FROM " + call + " ORDER BY 1").fetchall()
                require(got == [(r,) for r in rows], (sql,got))


def keys(conn, path, texts):
    for source, primary, timing, ddl, error in KEYS:
        schema = deepcopy(CATALOG)
        table, = schema["tables"]
        table["primaryKey"] = primary
        if timing is not None:
            table["primaryKeyDeferrable"] = timing
        if ddl == "UNIQUE(id)":
            table["uniqueKeys"] = [["id"]]
        path.write_text(json.dumps(schema))
        with conn.transaction(force_rollback=True):
            if ddl:
                conn.execute("ALTER TABLE events ADD " + ddl)
            present = conn.execute("""SELECT condeferrable FROM pg_constraint
                WHERE contype='p' AND conrelid='win.events'::regclass""").fetchall()
            require(present == ([(timing,)] if primary else []), (ddl,present))
            compare(conn,path,texts[source],error,[False],key=True)
    # Omitting the key list or its timing keeps a possible dependency open.
    for fields in [{}, {"primaryKey":["id"]}, {"primaryKey":["id"],"primaryKeyDeferrable":"false"},
                   {"primaryKey":["id"],"primaryKeyDeferrable":None}, {"primaryKey":[]}]:
        schema = deepcopy(CATALOG)
        table = schema["tables"][0]
        table.update(fields)
        if fields.get("primaryKey") == []:
            table["columns"][0]["primaryKey"] = True
        path.write_text(json.dumps(schema))
        for sql in texts[BY_ID]:
            report(path, sql, "outside")


def missing_relations(conn):
    import csv
    import psycopg

    source = ROOT / "fixtures/statement_families/sources/postgres/src/test/regress/sql/window.sql"
    contents = source.read_bytes()
    require(hashlib.sha256(contents).hexdigest() == WINDOW_SOURCE, "window source changed")
    script = contents.decode("utf-8")
    index = ROOT / "docs/corpus/typed-coverage-v0.37/2026-12-16-overloads/window-explain.tsv"
    with index.open() as f:
        rows = list(csv.DictReader(f, delimiter="\t"))
    require(len(rows) == 68, "window EXPLAIN evidence count")
    for original, printed in zip(rows[::2], rows[1::2], strict=True):
        query = script[int(original["start"]):int(original["end"])].strip()
        for sql, evidence in [(query, original), (canonical(query), printed)]:
            require(hashlib.sha256(sql.encode()).hexdigest() == evidence["sqlSha256"], sql)
            require(sql.lower().startswith("explain") and "analyze" not in sql.lower(), sql)
            try:
                with conn.transaction(force_rollback=True):
                    conn.execute(sql)
            except psycopg.Error as exc:
                require(exc.sqlstate == evidence["nativeSqlstate"] == "42P01", (sql, exc))
            else:
                raise AssertionError(("missing relation accepted", sql))
            for tier, status in [("contract", "invalid"), ("checked", "rejected")]:
                proc = invoke(["--assurance", tier], stdin=sql)
                result = json.loads(proc.stdout)
                require(proc.returncode == EXIT_CODES[status] and result["status"] == status, (sql, result))
                require(result["diagnostic"]["code"] == evidence[tier] == "postgresql.42P01", (sql, result))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--local-bin", type=Path, required=True)
    args = parser.parse_args()
    texts = pairs()
    with TemporaryDirectory() as tmp, local_cluster(args.local_bin) as conn:
        missing_relations(conn)
        path = Path(tmp) / "schema.json"
        with conn.transaction(force_rollback=True):
            conn.execute("CREATE SCHEMA win")
            conn.execute("SET LOCAL search_path=win,pg_catalog")
            for sql in SETUP + UPSTREAM_SETUP:
                conn.execute(sql)
            path.write_text(json.dumps(UPSTREAM))
            for source, nulls in zip(regression_queries(), NULLABLE, strict=True):
                compare(conn, path, texts[source], None, nulls)
            path.write_text(json.dumps(CATALOG))
            for source, error, nulls, execution in SELECTS:
                compare(conn, path, texts[source], error, nulls, execution)
            routines(conn,path,texts)
            keys(conn,path,texts)
    print(f"PASS: {len(NULLABLE)} upstream window queries, {len(SELECTS)} expressions, "
          f"{len(ROUTINES)} SQL bodies and {len(KEYS)} grouping contexts in both spellings on PG16.15")


if __name__ == "__main__":
    main()
