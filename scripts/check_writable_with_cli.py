#!/usr/bin/env python3
"""Compare writable WITH typing and selected row effects, and parse unchanged River sources."""
import argparse
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

import psycopg
from psycopg import pq

from check_assurance_cli import EXIT_CODES, invoke
from check_postgresql_cli import ROOT, connection
from check_procedure_call_cli import native as run_native

PROFILE = "sqlean-pg16-with-v0.1"
RIVER = {"jobCancel", "jobDelete", "jobDeleteMany", "jobGetAvailable", "jobRetry", "jobUpdate", "leaderResign"}


def sql_render(sql):
    proc = invoke(["--postgres"], stdin=sql)
    if proc.returncode:
        raise AssertionError((sql, proc.stderr))
    return proc.stdout.strip()


def registry():
    seen = set()
    for line in (ROOT / "fixtures/external_postgresql/river.jsonl").read_text().splitlines():
        row = json.loads(line)
        if row["symbol"] not in RIVER:
            continue
        if row["sql"] != row["raw_sql"] or row["transformations"]:
            raise AssertionError(row["id"])
        for sql in [row["sql"], sql_render(row["sql"])]:
            parsed = invoke(["--assurance", "syntax"], stdin=sql)
            if parsed.returncode or json.loads(parsed.stdout)["status"] != "parsed":
                raise AssertionError((row["id"], parsed.stderr))
            ast = invoke(["--ast"], stdin=sql)
            if ast.returncode or "Advanced.Statement.withStatement" not in ast.stdout:
                raise AssertionError((row["id"], ast.stderr))
        seen.add(row["symbol"])
    if seen != RIVER:
        raise AssertionError(seen)


CASES = [
    ("WITH moved(k) AS (DELETE FROM t WHERE id=1 RETURNING id) INSERT INTO log SELECT k FROM moved RETURNING id",
     "id", ["1"], "2|1"),
    ("WITH moved(k) AS (DELETE FROM t WHERE id=2 RETURNING id), copied AS (INSERT INTO log SELECT k FROM moved RETURNING id) "
     "SELECT id AS result FROM copied", "result", ["2"], "1|2"),
    ("WITH ids(k) AS (VALUES (1)) UPDATE t SET id = ids.k + 10 FROM ids WHERE t.id = ids.k RETURNING t.id",
     "id", ["11"], "2,11|"),
    ("WITH ids(k) AS (VALUES (2)) DELETE FROM t USING ids WHERE t.id = ids.k RETURNING ids.k",
     "k", ["2"], "1|"),
    ("WITH erased AS NOT MATERIALIZED (DELETE FROM t WHERE id=2) SELECT 1 AS flag", "flag", ["1"], "1|"),
    ("WITH RECURSIVE erased AS (DELETE FROM t WHERE id=2) SELECT 1 AS flag", "flag", ["1"], "1|"),
    ("WITH t AS (DELETE FROM t WHERE id=1) INSERT INTO t VALUES (3)", None, [], "2,3|"),
    ("WITH erased AS (DELETE FROM t WHERE id=1) SELECT (WITH erased(n) AS (VALUES (3)) SELECT n FROM erased) AS n",
     "n", ["3"], "2|"),
]

BAD = [
    ("WITH t AS (DELETE FROM t) SELECT 1 FROM t", "with_returning"),
    ("WITH gone AS (DELETE FROM t) SELECT 1 WHERE EXISTS (SELECT 1 FROM gone)", "with_returning"),
    ("WITH gone AS (DELETE FROM t), readgone AS (SELECT 1 FROM gone) SELECT 1", "with_returning"),
    ("WITH gone AS (DELETE FROM t) INSERT INTO log SELECT 1 FROM gone", "with_returning"),
    ("WITH gone AS (DELETE FROM t) DELETE FROM t USING gone", "with_returning"),
    ("WITH gone(x) AS (DELETE FROM t) SELECT 1", "with_aliases"),
    ("WITH a AS (DELETE FROM t), a AS (SELECT 1) SELECT 1", "with_duplicate"),
    ("WITH RECURSIVE t AS (DELETE FROM t) SELECT 1", "with_recursive_dependency"),
]


def native(psql, sql, success=True):
    setup = "CREATE TEMP TABLE t(id int NOT NULL); CREATE TEMP TABLE log(id int NOT NULL); INSERT INTO t VALUES (1),(2);"
    state = ("SELECT coalesce((SELECT string_agg(id::text, ',' ORDER BY id) FROM t), '') || '|' || "
             "coalesce((SELECT string_agg(id::text, ',' ORDER BY id) FROM log), '') AS state")
    proc = subprocess.run([*psql, "-XAq", "-P", "footer=off", "-v", "ON_ERROR_STOP=1",
                           "-c", setup, "-c", sql, "-c", state], capture_output=True, text=True, timeout=30)
    if (proc.returncode == 0) != success:
        raise AssertionError((sql, proc.stdout, proc.stderr))
    return proc.stdout.strip().splitlines()


def report(path, sql, tier="contract", status="valid", extra=()):
    p = invoke(["--schema", str(path), "--assurance", tier, *extra], stdin=sql)
    doc = json.loads(p.stdout)
    if (p.returncode, doc["profile"], doc["status"]) != (EXIT_CODES[status], PROFILE, status):
        raise AssertionError((sql, p.stderr, doc))
    return doc


def nominal_error(path, psql, setup, sql, state):
    for spelling in (sql, sql_render(sql)):
        result = invoke(["--assurance", "contract", "--schema", str(path)], stdin=spelling)
        doc = json.loads(result.stdout)
        assert (result.returncode, doc["status"]) == (EXIT_CODES["invalid"], "invalid"), (spelling, doc)
        assert doc["diagnostic"]["code"] == "postgresql." + state and "outputColumns" not in doc, (spelling, doc)
        run_native(psql, "BEGIN; " + setup + " PREPARE bad AS " + spelling.rstrip(";") + "; ROLLBACK;", state)


def nominal_pair(conn, path, enums, sql, state="00000", guard=None):
    """Parse and Describe both spellings. Do not Bind or Execute the statements."""
    def typed(text):
        result = invoke(["--postgres-typed", "--schema", str(path)], stdin=text)
        assert result.returncode == 0, (text, result.stderr)
        [entry] = json.loads(result.stdout)["statements"]
        return entry

    source = typed(sql)
    rendered = source["canonical"]
    other = typed(rendered)
    for key in ("canonical", "ast", "static"):
        assert source[key] == other[key], (sql, rendered, key)
    doc = source["static"]
    for text in (sql, rendered):
        with conn.transaction(force_rollback=True):
            prepared = conn.pgconn.prepare(b"", text.encode())
            if state != "00000":
                assert prepared.status == pq.ExecStatus.FATAL_ERROR, (text, prepared.status)
                assert prepared.error_field(pq.DiagnosticField.SQLSTATE).decode() == state, (text, prepared.error_message)
            else:
                assert prepared.status == pq.ExecStatus.COMMAND_OK, (text, prepared.error_message)
                desc = conn.pgconn.describe_prepared(b"")
                assert desc.status == pq.ExecStatus.COMMAND_OK, (text, desc.error_message)
            if guard:
                assert doc["status"] == "unsupported" and doc["diagnostic"]["code"] == guard, (text, doc)
                continue
            if state != "00000":
                assert doc["status"] == "invalid" and doc["diagnostic"]["code"] == "postgresql." + state, (text, doc)
                assert "outputColumns" not in doc, (text, doc)
                continue
            assert doc["status"] == "valid" and doc["catalogUnchanged"], (text, doc)
            columns = []
            for i in range(desc.nfields):
                name, oid = desc.fname(i).decode(), desc.ftype(i)
                assert desc.fmod(i) == -1, (text, i, desc.fmod(i))
                builtin = {20: "bigint", 26: "oid", 27: "tid", 28: "xid"}
                if oid in builtin:
                    columns.append({"name": name, "type": builtin[oid], "nullable": False})
                else:
                    enum = enums[oid]
                    columns.append({"name": name, "type": f'"app"."{enum}"', "nullable": False,
                                    "typeIdentity": {"schema": "app", "name": enum, "array": False}})
            assert doc["outputColumns"] == columns, (text, doc, columns)
            assert doc["outputCollations"] == [None] * len(columns), (text, doc)


def nominal_boundaries(path, psql, inputs):
    with psycopg.connect(host=psql[psql.index("-h") + 1], user=psql[psql.index("-U") + 1],
                         dbname="postgres", autocommit=True) as conn, conn.transaction(force_rollback=True):
        assert conn.info.server_version == 160015
        conn.execute("CREATE SCHEMA app")
        conn.execute("SET LOCAL search_path=app,pg_catalog")
        conn.execute("CREATE TYPE state AS ENUM ('ready','active')")
        conn.execute("CREATE TABLE job(id bigint NOT NULL,state state NOT NULL)")
        enums = {conn.execute("SELECT 'app.state'::regtype::oid").fetchone()[0]: "state"}
        for sql in (
            "INSERT INTO job(id,state) SELECT 7 AS x,'ready' AS y RETURNING *",
            "INSERT INTO job SELECT 8,'active' RETURNING state AS mood",
            "INSERT INTO job(id,state) SELECT 3,'active'::state RETURNING id",
            "INSERT INTO job SELECT 5,NULL RETURNING state",
            "DELETE FROM job WHERE state IN ('ready','active') RETURNING state",
            "DELETE FROM job WHERE state IN (SELECT state FROM job) RETURNING id",
            "DELETE FROM job WHERE state IN (SELECT state FROM job j WHERE id=2) RETURNING state",
            "DELETE FROM job WHERE state='active'::state RETURNING *",
            "DELETE FROM job WHERE state=state RETURNING tableoid",
            "DELETE FROM job j RETURNING j.ctid, j.*, j.xmin, j.xmax, j.tableoid AS relation",
            "WITH s AS (SELECT state FROM job) DELETE FROM job j USING s RETURNING j.ctid, s.state, *",
            "WITH s AS (DELETE FROM job RETURNING tableoid AS origin, state) SELECT state, origin FROM s",
            "WITH s AS (SELECT id,state FROM job) DELETE FROM job j USING s WHERE j.id=s.id RETURNING *",
            "WITH s AS (SELECT id,state FROM job) DELETE FROM job j USING s WHERE j.id=s.id RETURNING s.*",
            "WITH s AS (SELECT state AS k FROM job) DELETE FROM job j USING s RETURNING k",
            "WITH s AS (SELECT state FROM job) UPDATE job j SET state=s.state FROM s RETURNING s.state AS mood",
            "WITH s AS (SELECT id,state FROM job) UPDATE job j SET state=s.state FROM s RETURNING s.*,j.*",
            "WITH s AS (SELECT id,state FROM job) UPDATE job j SET state=s.state FROM s RETURNING *",
            "WITH s AS (DELETE FROM job RETURNING state) DELETE FROM job WHERE state IN (SELECT state FROM s)",
            "WITH s AS (SELECT state FROM job) SELECT id FROM job WHERE state IN (SELECT s.state FROM s)",
            "WITH s AS (SELECT id FROM job) DELETE FROM job WHERE state IN (SELECT state FROM s)",
            "WITH s AS (SELECT state FROM job) DELETE FROM job j WHERE id IN (SELECT j.id FROM s)",
            "WITH s AS (SELECT id AS state FROM job) UPDATE job j SET state='ready' FROM s WHERE j.id=s.state "
            "RETURNING j.state,s.state",
            "WITH s AS (SELECT id AS state FROM job) DELETE FROM job j USING s WHERE j.id=s.state RETURNING j.state,s.state",
            "WITH s AS (SELECT state,id FROM job) SELECT * FROM job j JOIN s ON j.id=s.id",
            "WITH s AS (SELECT state,id FROM job) SELECT s.* FROM job j JOIN s ON j.id=s.id",
            "WITH s AS (DELETE FROM job RETURNING id,state) SELECT job.id,s.state FROM job JOIN s ON job.id=s.id",
        ):
            nominal_pair(conn, path, enums, sql)
        for sql, state in (
            ("INSERT INTO job(id,state) SELECT 3,'typo'", "22P02"),
            ("INSERT INTO job SELECT 5,'active'::text RETURNING id", "42804"),
            ("INSERT INTO job VALUES (4,'bad'::state) RETURNING count(*)", "22P02"),
            ("INSERT INTO job VALUES (5,'ready'),(6,'typo') RETURNING *", "22P02"),
            ("INSERT INTO job VALUES (5,'ready'::text),(6,'typo'::state)", "42804"),
            ("UPDATE job SET state='typo' WHERE false", "22P02"),
            ("UPDATE job SET state='bad' WHERE tableoid IS NULL", "22P02"),
            ("UPDATE job SET state='typo' RETURNING count(*)", "42803"),
            ("UPDATE job SET state='typo' WHERE missing", "42703"),
            ("UPDATE job SET state='typo' WHERE state='ready'::text RETURNING count(*)", "42883"),
            ("UPDATE job SET state='typo' RETURNING count(missing)", "42703"),
            ("UPDATE job SET state='typo',id=missing", "42703"),
            ("UPDATE job SET state='active'::varchar", "42804"),
            ("UPDATE job SET state=id", "42804"),
            ("UPDATE job SET id=state", "42804"),
            ("UPDATE job SET state=true", "42804"),
            ("UPDATE job SET state=CASE WHEN id=3 THEN 'ready' ELSE 'typo' END", "42804"),
            ("DELETE FROM job RETURNING max(id)", "42803"),
            ("DELETE FROM job WHERE state IN ('ready','bad')", "22P02"),
            ("DELETE FROM job WHERE state IN ('typo','active'::text)", "22P02"),
            ("DELETE FROM job WHERE state IN ('ready'::text,'bad')", "42883"),
            ("DELETE FROM job WHERE state IN ('ready'::text,'bad'::state)", "22P02"),
            ("DELETE FROM job WHERE id=state", "42883"),
            ("WITH s AS (SELECT state FROM job) DELETE FROM job j WHERE id IN (SELECT j.state FROM s)", "42883"),
            ("WITH s AS (SELECT state FROM job) DELETE FROM job j WHERE id IN (SELECT j.id FROM s j)", "42703"),
            ("WITH s AS (SELECT id FROM job) DELETE FROM job WHERE state IN (SELECT missing FROM s)", "42703"),
            ("WITH s AS (SELECT state AS a,state AS a FROM job) SELECT s.a FROM s", "42702"),
            ("WITH s AS (SELECT id,state FROM job) UPDATE job j SET state=s.state FROM s WHERE j.id=s.id RETURNING state",
             "42702"),
            ("WITH s AS (SELECT state,id FROM job) SELECT state FROM job j JOIN s ON j.id=s.id", "42702"),
            ("WITH s AS (DELETE FROM job) UPDATE job SET state='bad' FROM s", "0A000"),
            ("WITH s AS (SELECT id FROM job) DELETE FROM job USING s AS job RETURNING count(*)", "42712"),
            ("WITH s AS (INSERT INTO job VALUES (4,'typo') RETURNING state) SELECT missing FROM s", "22P02"),
            ("WITH s AS (INSERT INTO job SELECT 4,'ready' RETURNING state) SELECT missing FROM s", "42703"),
        ):
            nominal_pair(conn, path, enums, sql, state)
        # A successful stock functional projection cannot be refuted as a missing field.
        nominal_pair(conn, path, enums,
                     "WITH s AS (SELECT id FROM job) DELETE FROM job j WHERE id IN (SELECT s.pg_typeof FROM s)",
                     guard="column_type")
        # Matching labels do not make two enum definitions interchangeable.
        conn.execute("CREATE TYPE status AS ENUM ('ready','active')")
        conn.execute("ALTER TABLE job ADD other status NOT NULL")
        enums[conn.execute("SELECT 'app.status'::regtype::oid").fetchone()[0]] = "status"
        extended = json.loads(json.dumps(inputs))
        extended["tables"][0]["columns"].append({"name": "other", "type": "app.status", "nullable": False})
        extended["typeCatalog"]["enums"].append({"name": "status", "schema": "app", "labels": ["ready", "active"]})
        path.write_text(json.dumps(extended))
        for sql, state in (
            ("UPDATE job SET state=other", "42804"),
            ("UPDATE job SET state='bad'::status", "22P02"),
            ("DELETE FROM job WHERE state=other", "42883"),
            ("DELETE FROM job WHERE state IN (SELECT other FROM job)", "42883"),
            ("WITH s AS (SELECT other FROM job) UPDATE job SET state='ready' FROM s RETURNING s.other", "00000"),
        ):
            nominal_pair(conn, path, enums, sql, state)
        # An ordinary unqualified TEXT cast can bind an enum in app, unlike
        # a schema-qualified cast to the stock type.
        conn.execute("CREATE TYPE app.text AS ENUM ('ready','active')")
        extended["typeCatalog"]["enums"].append({"name": "text", "schema": "app", "labels": ["ready", "active"]})
        path.write_text(json.dumps(extended))
        for sql, state in (
            ("UPDATE job SET state='bad'::text", "22P02"),
            ("UPDATE job SET state='bad'::pg_catalog.text", "42804"),
            ("DELETE FROM job WHERE state='bad'::text", "22P02"),
            ("DELETE FROM job WHERE state='bad'::pg_catalog.text", "42883"),
        ):
            nominal_pair(conn, path, enums, sql, state)
        path.write_text(json.dumps(inputs))


def nominal_rows(path, psql):
    inputs = {"tables": [{"name": "job", "schema": "app", "exposeUnqualified": True, "columns": [
        {"name": "id", "type": "bigint", "nullable": False},
        {"name": "state", "type": "app.state", "nullable": False}]}],
        "typeCatalog": {"searchPath": ["app", "pg_catalog"], "enums": [
            {"schema": "app", "name": "state", "labels": ["ready", "active"]}], "relations": [
            {"schema": "app", "name": "job"}]}}
    path.write_text(json.dumps(inputs))
    setup = ("CREATE SCHEMA app; SET search_path=app,pg_catalog; CREATE TYPE state AS ENUM ('ready','active'); "
             "CREATE TABLE job(id bigint NOT NULL,state state NOT NULL); INSERT INTO job VALUES (1,'ready'),(2,'active');")
    source = ("WITH locked(k, status) AS (SELECT id,state FROM job AS j WHERE state != 'active' ORDER BY id "
              "LIMIT 1 FOR UPDATE OF j SKIP LOCKED), deleted AS (DELETE FROM job AS j WHERE id IN "
              "(SELECT l.k FROM locked AS l) RETURNING j.id,j.state) SELECT j.id,j.state FROM job j "
              "WHERE j.id IN (SELECT id FROM deleted) ORDER BY j.id")
    for sql in (source, sql_render(source)):
        doc = report(path, sql)
        assert [(c["name"], c["type"], c["nullable"]) for c in doc["outputColumns"]] == [
            ("id", "bigint", False), ("state", '"app"."state"', False)], doc
        assert doc["outputColumns"][1]["typeIdentity"] == {"name": "state", "schema": "app", "array": False}, doc
        assert doc["outputCollations"] == [None, None], doc
        p = subprocess.run([*psql, "-XqAt", "-v", "ON_ERROR_STOP=1"], input="BEGIN; " + setup + sql.rstrip(";") +
                           "; SELECT id,state FROM job ORDER BY id; ROLLBACK;", text=True, capture_output=True)
        assert p.returncode == 0 and p.stdout.splitlines() == ["1|ready", "2|active"], (sql, p)
    from_cte = ("WITH job(k, s) AS (DELETE FROM app.job WHERE state='ready' RETURNING id,state), "
                "again AS (SELECT moved.s AS result FROM job AS moved) SELECT result FROM again")
    doc = report(path, from_cte)
    assert doc["outputColumns"] == [{"name": "result", "type": '"app"."state"', "nullable": False,
                                     "typeIdentity": {"schema": "app", "name": "state", "array": False}}], doc
    p = subprocess.run([*psql, "-XqAt", "-v", "ON_ERROR_STOP=1"], input="BEGIN; " + setup + from_cte +
                       "; SELECT id,state FROM job ORDER BY id; ROLLBACK;", text=True, capture_output=True)
    assert p.returncode == 0 and p.stdout.splitlines() == ["ready", "2|active"], p
    update = ("WITH selected(k) AS (SELECT id FROM job WHERE state='ready' FOR UPDATE) "
              "UPDATE job AS j SET id=k+9 FROM selected WHERE j.id=k RETURNING j.id,j.state")
    for sql in (update, sql_render(update)):
        doc = report(path, sql)
        assert doc["outputColumns"][1]["typeIdentity"]["name"] == "state", doc
        p = subprocess.run([*psql, "-XqAt", "-v", "ON_ERROR_STOP=1"], input="BEGIN; " + setup + sql.rstrip(";") +
                           "; SELECT id,state FROM job ORDER BY id; ROLLBACK;", text=True, capture_output=True)
        assert p.returncode == 0 and p.stdout.splitlines() == ["10|ready", "2|active", "10|ready"], (sql, p)
    for sql, expected in [
        ("INSERT INTO job VALUES (3,'ready') RETURNING id,state", ["3|ready"]),
        ("UPDATE job SET state = CASE WHEN id=1 THEN 'active'::state ELSE state END RETURNING id,state",
         ["1|active", "2|active"]),
        ("WITH selected AS (SELECT id,state FROM job) UPDATE job SET state=selected.state FROM selected "
         "WHERE job.id=selected.id RETURNING job.id,job.state", ["1|ready", "2|active"]),
        ("DELETE FROM job WHERE id IN (SELECT id FROM job WHERE state='ready' ORDER BY id LIMIT 1) "
         "RETURNING id,state", ["1|ready"]),
        ("WITH selected AS (SELECT id FROM job), erased AS (DELETE FROM job USING selected "
         "WHERE job.id=selected.id AND job.state='ready' RETURNING job.id,job.state) "
         "SELECT id,state FROM job WHERE id NOT IN (SELECT id FROM erased) UNION SELECT id,state FROM erased",
         ["1|ready", "2|active"]),
    ]:
        for spelling in [sql, sql_render(sql)]:
            doc = json.loads(invoke(["--assurance", "contract", "--schema", str(path)], stdin=spelling).stdout)
            assert doc["status"] == "valid" and doc["outputColumns"][1]["typeIdentity"] == {
                "schema":"app", "name":"state", "array":False}, (spelling,doc)
            rows = run_native(psql, "BEGIN; " + setup + spelling.rstrip(";") + "; ROLLBACK;").splitlines()
            assert sorted(rows) == sorted(expected), (spelling,rows)
    effects = ("WITH src AS (UPDATE job SET state=state RETURNING id,state), effect AS "
               "(SELECT id, CASE WHEN id=1 THEN pg_notify('queue'::text,'ok'::text) END AS notified "
               "FROM src WHERE state IN ('ready','active')) ")
    for sql in [effects + "SELECT id,notified FROM effect", sql_render(effects + "SELECT id,notified FROM effect")]:
        doc = report(path,sql)
        assert doc["outputColumns"][1] == {"name":"notified","type":"void","nullable":True}, (sql,doc)
        rows = run_native(psql, "BEGIN; " + setup + sql.rstrip(";") + "; ROLLBACK;").splitlines()
        assert sorted(rows) == ["1|","2|"], (sql,rows)
    observed = run_native(psql,"BEGIN; " + setup + effects +
                          "SELECT id,pg_typeof(notified)::oid,notified IS NULL FROM effect ORDER BY id; ROLLBACK;")
    assert observed.splitlines() == ["1|2278|f","2|2278|t"], observed
    for sql, state in [
        ("INSERT INTO job VALUES (3,'typo')", "22P02"),
        ("UPDATE job SET state=CASE WHEN id=1 THEN 'active' ELSE 'ready' END", "42804"),
        ("UPDATE job SET state='active'::text", "42804"),
        ("UPDATE job SET state='active' RETURNING count(*)", "42803"),
        ("WITH s AS (SELECT id,state FROM job) UPDATE job SET state=state FROM s", "42702"),
        ("WITH s AS (SELECT id FROM job) DELETE FROM job USING s WHERE id=1", "42702"),
        ("DELETE FROM job WHERE id IN (SELECT state FROM job)", "42883"),
        ("WITH x AS (DELETE FROM job WHERE false RETURNING id,state) "
         "(SELECT id,state FROM job FOR UPDATE) UNION ALL SELECT id,state FROM x", "0A000"),
        (effects + "UPDATE job SET state=notified FROM effect", "42804"),
    ]:
        nominal_error(path, psql, setup, sql, state)
    nominal_boundaries(path, psql, inputs)
    # The independent scalar WITH rules can use a different registered table
    # while the entire mixed catalog and effective enum snapshot remain present.
    inputs["tables"].append({"name": "log", "columns": [{"name": "n", "type": "integer"}]})
    path.write_text(json.dumps(inputs))
    pure = report(path, "WITH d AS (DELETE FROM log RETURNING n) SELECT n FROM d")
    assert pure["outputColumns"][0]["type"] == "int32", pure
    for sql, state in [
        (source.replace("SELECT l.k", "SELECT bad.k"), "42P01"),
        (source.replace("SELECT id FROM deleted", "SELECT state FROM deleted"), "42883"),
        (source.replace("FOR UPDATE OF j", "FOR UPDATE OF bad"), "42P01"),
        (source.replace("RETURNING j.id,j.state", "RETURNING j.unknown"), "42703"),
        (update.replace("selected(k)", "selected(state)").replace("id=k+9", "id=state+9").replace("j.id=k", "j.id=selected.state"),
         "42702"),
        (update.replace("FROM selected WHERE", "FROM selected AS j WHERE"), "42712"),
        # A same-named CTE shadows the base in SELECT, including when it lacks RETURNING.
        ("WITH job AS (DELETE FROM job) SELECT id,state FROM job", "0A000"),
        ("WITH job AS (DELETE FROM job RETURNING state) SELECT id,state FROM job", "42703"),
    ]:
        nominal_error(path, psql, setup, sql, state)
    inputs["typeCatalog"]["enums"] = []
    path.write_text(json.dumps(inputs))
    for sql, guard in ((source, "environment_type"), ("UPDATE job SET state='typo'", "catalog_declarations")):
        for spelling in (sql, sql_render(sql)):
            result = invoke(["--assurance", "contract", "--schema", str(path)], stdin=spelling)
            doc = json.loads(result.stdout)
            assert doc["status"] == "unsupported" and doc["diagnostic"]["code"] == guard, doc


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--local-bin", required=True)
    args = parser.parse_args()
    registry()
    with TemporaryDirectory() as tmp, connection(args) as psql:
        path = Path(tmp) / "schema.json"
        path.write_text(json.dumps({"tables": [{"name": n, "columns": [
            {"name": "id", "type": "int", "nullable": False}]} for n in ["t", "log"]]}))
        for sql, label, rows, after in CASES:
            expected = ([] if label is None else [label]) + rows + ["state", after]
            rendered = sql_render(sql)
            for spelling, tier, status in [(sql, "contract", "valid"), (rendered, "checked", "checked")]:
                doc = report(path, spelling, tier, status)
                names = [c["name"] for c in doc["outputColumns"]]
                if names != ([] if label is None else [label]) or doc["catalogUnchanged"] is not True:
                    raise AssertionError((sql, doc))
                got = native(psql, spelling)
                if got != expected:
                    raise AssertionError((spelling, expected, got))
        for sql, code in BAD:
            status = "unsupported" if code == "with_recursive_dependency" else "invalid"
            if report(path, sql, status=status)["diagnostic"]["code"] != code:
                raise AssertionError((sql, code))
            native(psql, sql, success=False)
        bound = "WITH d AS (DELETE FROM t WHERE id=$1 RETURNING id) SELECT id+$2 AS n FROM d"
        report(path, bound, extra=["--param-types", "int,int"])
        got = native(psql, "PREPARE demo(int,int) AS " + sql_render(bound) + " EXECUTE demo(1,5)")
        if got != ["n", "6", "state", "2|"]:
            raise AssertionError(got)
        nominal_rows(path, psql)
    print(f"Passed {len(RIVER)} unchanged River source pairs, {len(CASES)} native original/canonical row and effect comparisons, "
          f"{len(BAD)} native rejection cases and a cross-statement parameter binding; registered-type DML, nullable void OID 2278, qualified joins, lock scope and row effects passed.")


if __name__ == "__main__":
    main()
