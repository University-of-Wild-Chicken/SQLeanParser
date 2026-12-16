#!/usr/bin/env python3
"""Compare ROW_NUMBER projections, window key resolution, descriptors and rankings with PostgreSQL 16."""
import argparse
from dataclasses import dataclass
import json
from pathlib import Path
import tempfile

from check_assurance_cli import EXIT_CODES, invoke
from check_postgresql_cli import connection, run, sql_literal
from check_postgresql_grammar_cli import require, strict_json

PROFILE = "sqlean-pg16-window-v0.1"
CATALOG = {
    "tables": [
        {
            "name": "events",
            "schema": "win",
            "exposeUnqualified": True,
            "columns": [
                {"name": "id", "type": "int"},
                {"name": "team", "type": "text"},
                {"name": "score", "type": "int", "nullable": True},
                {"name": "j", "type": "json", "nullable": True},
                {"name": "ja", "type": "json[]", "nullable": True},
            ],
            "columnCollations": [{"column": "team", "collation": "C"}],
        }
    ]
}
SETUP = [
    'CREATE TABLE events(id int NOT NULL, team text COLLATE "C" NOT NULL, score int, j json, ja json[]);',
    "INSERT INTO events(id,team,score) VALUES(1,'a',7),(2,'a',NULL),(3,'a',7),(4,'b',2),(5,'b',NULL);",
]
TYPES = {"int32": "integer", "bigint": "bigint", "text": "text"}
ID = ("id", "int32", False, None)
TEAM = ("team", "text", False, "C")


def rank(label="row_number"):
    return (label, "bigint", False, None)


@dataclass(frozen=True)
class Case:
    sql: str
    status: str = "valid"
    sqlstate: str = "00000"
    cols: tuple = ()
    rows: tuple = ()
    profile: str = PROFILE
    depth: int = 1024


def cases():
    return [
        Case("SELECT row_number() OVER ()", cols=(rank(),), rows=("1",)),
        Case(
            'SELECT id, pg_catalog.row_number() OVER (PARTITION BY team ORDER BY score DESC NULLS LAST, id DESC) AS "Position" '
            "FROM events",
            cols=(ID, rank("Position")),
            rows=("1|2", "2|3", "3|1", "4|1", "5|2"),
        ),
        Case(
            "SELECT e.id, row_number() OVER (ORDER BY e.score ASC NULLS FIRST, e.id) AS n "
            "FROM win.events AS e WHERE e.id < 5",
            cols=(ID, rank("n")),
            rows=("1|3", "2|1", "3|4", "4|2"),
        ),
        Case(
            "SELECT id, score AS team, row_number() OVER (PARTITION BY team ORDER BY id) AS n FROM events",
            cols=(ID, ("team", "int32", True, None), rank("n")),
            rows=("1|7|1", "2||2", "3|7|3", "4|2|1", "5||2"),
        ),
        Case(
            "SELECT s.*, row_number() OVER (ORDER BY s.id DESC) AS n FROM (SELECT id,team FROM events) s",
            cols=(ID, TEAM, rank("n")),
            rows=("1|a|5", "2|a|4", "3|a|3", "4|b|2", "5|b|1"),
        ),
        Case(
            "SELECT id, row_number() OVER (ORDER BY win.events.id), row_number() OVER (ORDER BY id DESC) FROM events",
            cols=(ID, rank(), rank()),
            rows=("1|1|5", "2|2|4", "3|3|3", "4|4|2", "5|5|1"),
        ),
        Case("SELECT row_number() OVER (PARTITION BY team) FROM events", cols=(rank(),)),
        Case(
            "SELECT row_number() OVER (ORDER BY id) FROM events e JOIN events f ON e.id=f.id",
            "invalid",
            "42702",
        ),
        Case("SELECT row_number() OVER (ORDER BY absent) FROM events", "invalid", "42703"),
        Case(
            "SELECT team AS alias_only, row_number() OVER (PARTITION BY alias_only) FROM events",
            "invalid",
            "42703",
        ),
        Case("SELECT row_number() OVER (ORDER BY j) FROM events", "invalid", "42883"),
        Case("SELECT row_number() OVER (PARTITION BY j) FROM events", "invalid", "42883"),
        Case("SELECT row_number() OVER (ORDER BY ja) FROM events", "invalid", "42883"),
        Case("SELECT row_number() OVER () FROM events FOR UPDATE", "invalid", "0A000"),
        Case("SELECT row_number() OVER () FROM events WHERE row_number() OVER ()=1", "invalid", "42P20"),
        Case("SELECT DISTINCT row_number() OVER () FROM events", cols=(rank(),), rows=('1', '2', '3', '4', '5')),
        Case("SELECT row_number() OVER () FROM events GROUP BY team", cols=(rank(),), rows=('1', '2')),
        Case("SELECT row_number() OVER () FROM events ORDER BY 1", cols=(rank(),), rows=('1', '2', '3', '4', '5')),
        Case(
            "SELECT CASE WHEN id>2 THEN row_number() OVER (ORDER BY id) ELSE 0 END AS n FROM events",
            cols=(rank("n"),), rows=("0","0","3","4","5"),
        ),
        Case("SELECT rank() OVER (ORDER BY team) AS r FROM events GROUP BY team ORDER BY 1",
             cols=(rank("r"),), rows=("1","2")),
        Case("SELECT DISTINCT row_number() OVER (ORDER BY id) AS n FROM events ORDER BY 1 DESC",
             cols=(rank("n"),), rows=("1","2","3","4","5")),
        Case("SELECT dense_rank() OVER (ORDER BY score) FROM events FOR SHARE NOWAIT",
             "invalid", "0A000"),
        Case("SELECT rank() OVER (ORDER BY score) FROM events WHERE row_number() OVER ()>2",
             "invalid", "42P20"),
        Case("SELECT row_number() OVER (ORDER BY score) FROM events GROUP BY team", "unsupported", "42803"),
        Case("SELECT row_number() OVER () FROM events ORDER BY 2", "invalid", "42P10"),
        Case("SELECT row_number() OVER () AS " + "a" * 64, "unsupported"),
        Case(
            "SELECT row_number() OVER () FROM (SELECT 1 FROM events AS "
            + "x" * 63
            + "a JOIN events AS "
            + "x" * 63
            + "b ON TRUE) q",
            "unsupported",
            "42712",
        ),
        Case("SELECT row_number() OVER ()", "inconclusive", depth=0),
        Case("SELECT row_number() OVER (ORDER BY id ROWS UNBOUNDED PRECEDING) FROM events", cols=(rank(),), rows=("1","2","3","4","5")),
        Case("SELECT row_number() OVER w FROM events WINDOW w AS (ORDER BY id)", cols=(rank(),), rows=("1","2","3","4","5")),
    ]


def static(case, path):
    syntax = invoke(["--assurance", "syntax"], stdin=case.sql)
    if case.status == "parse-error":
        require(
            syntax.returncode == 1 and not syntax.stdout and syntax.stderr.startswith("parse error:"),
            case.sql,
        )
        return [case.sql]
    require(syntax.returncode == 0 and strict_json(syntax.stdout)["status"] == "parsed", case.sql)
    args = ["--assurance", "contract", "--schema", str(path), "--max-depth", str(case.depth)]
    result = invoke(args, stdin=case.sql)
    require(not result.stderr and result.stdout, f"{case.sql}: {result.stderr}")
    payload = strict_json(result.stdout)
    require(
        result.returncode == EXIT_CODES[case.status]
        and payload["status"] == case.status
        and payload["profile"] == case.profile,
        f"{case.sql}: {payload}",
    )
    if case.status != "valid":
        require(
            payload["evidence"] == "none"
            and payload["diagnostic"]["code"]
            and "outputColumns" not in payload,
            case.sql,
        )
        if case.status == "invalid" and (case.sqlstate in {"0A000", "42P20", "42P10"} or
                                         case.sql == "SELECT row_number() OVER (ORDER BY ja) FROM events"):
            require(payload["diagnostic"]["code"] == "postgresql." + case.sqlstate, (case, payload))
            rendered = invoke(["--postgres"], stdin=case.sql)
            require(rendered.returncode == 0 and rendered.stdout, case.sql)
            canonical = rendered.stdout.strip()
            require(strict_json(invoke(args, stdin=canonical).stdout) == payload, (canonical, payload))
            return [case.sql, canonical]
        return [case.sql]
    require(
        payload["evidence"] == "declarative-derivation"
        and payload["typePrecision"] == "exact"
        and payload["catalogUnchanged"] is True
        and payload["outputColumns"] == [{"name": n, "type": t, "nullable": b} for n, t, b, _ in case.cols]
        and payload["outputCollations"] == [c for _, _, _, c in case.cols],
        f"{case.sql}: {payload}",
    )
    rendered = invoke(["--postgres"], stdin=case.sql)
    require(rendered.returncode == 0 and rendered.stdout, case.sql)
    canonical = rendered.stdout.strip()
    require(
        strict_json(invoke(args, stdin=canonical).stdout) == payload,
        f"canonical window metadata: {canonical}",
    )
    return [case.sql, canonical]


def native(psql, rows):
    cmds = [
        "BEGIN;",
        "CREATE SCHEMA win;",
        "SET LOCAL search_path=win,pg_catalog;",
        "SET LOCAL statement_timeout='5s';",
        *SETUP,
        "CREATE FUNCTION pg_temp.observe(q text) RETURNS text LANGUAGE plpgsql AS $$ BEGIN EXECUTE q; "
        "RETURN '00000'; EXCEPTION WHEN OTHERS THEN RETURN SQLSTATE; END $$;",
    ]
    expected = []
    for i, (case, forms) in enumerate(rows):
        for sql in forms:
            tag = "window-" + str(i)
            sql = sql.strip().removesuffix(";")
            cmds += [
                "\\echo " + tag,
                "SELECT pg_temp.observe(" + sql_literal("PREPARE window_q AS " + sql) + ");",
            ]
            expected += [tag, case.sqlstate]
            if case.sqlstate == "00000":
                if case.status == "valid":
                    cmds += ["EXECUTE window_q", "\\gdesc"]
                    expected.extend(n + "|" + TYPES[t] for n, t, _, _ in case.cols)
                    if case.rows:
                        # The outer sort is solely for observing correspondence by stable ID. It is absent from the tested SQL.
                        cmds.append("SELECT * FROM (" + sql + ") observed ORDER BY 1;")
                        expected.extend(case.rows)
                cmds.append("DEALLOCATE window_q;")
    cmds.append("ROLLBACK;")
    output = run([*psql, "-XqAt", "-v", "ON_ERROR_STOP=1"], input="\n".join(cmds)).stdout.splitlines()
    for i, want in enumerate(expected):
        if output[i : i + 1] != [want]:
            tag = next((s for s in reversed(expected[: i + 1]) if s.startswith("window-")), "setup")
            raise AssertionError(f"{tag}: expected {want}, got {output[i:i+1]}")
    require(len(output) == len(expected), "unexpected native window output")


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--local-bin", required=True)
    args = ap.parse_args()
    with tempfile.TemporaryDirectory() as tmp, connection(args) as psql:
        version = run([*psql, "-XAtc", "SHOW server_version_num"]).stdout.strip()
        require(160000 <= int(version) < 170000, "PostgreSQL 16 required")
        path = Path(tmp) / "window-schema.json"
        path.write_text(json.dumps(CATALOG))
        rows = [(case, static(case, path)) for case in cases()]
        native(psql, rows)
    print(
        f"PASS: {len(rows)} ROW_NUMBER cases, {sum(len(forms) for _,forms in rows)} native SQLSTATEs, "
        f"{sum(len(forms) for c,forms in rows if c.status=='valid')} result descriptions, PostgreSQL {version}"
    )


if __name__ == "__main__":
    main()
