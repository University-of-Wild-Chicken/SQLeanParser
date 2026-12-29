#!/usr/bin/env python3
"""Check PostgreSQL 16.15 expression windows by Parse/Describe without execution."""
import argparse
import json
from pathlib import Path
import re
from tempfile import TemporaryDirectory

from audit_application_contracts import observe, same_type
from check_assurance_cli import EXE, EXIT_CODES
from check_initial_definitions_cli import fingerprint, typed
from check_postgresql_cli import connection
from check_postgresql_grammar_cli import require
from check_prepared_materialization_cli import invoke
from check_vendored_postgresql_cli import source_spans, vendored_sources


WINDOW = "sqlean-pg16-window-v0.1"
EXPLAIN = "sqlean-pg16-explain-v0.1"
VIEW = "sqlean-pg16-view-definition-v0.1"
INITIAL = "sqlean-pg16-initial-catalog-v0.1"
REVIEWED = "80b8ab53df7413de1f68b9e004046f7cfd577eef343bae96687e61a0f91a1cfd"
LINES = {"src/test/regress/sql/sqljson.sql": {178, 255, 272, 427, 437, 449, 453},
         "src/test/regress/sql/window.sql": {327, 572, 575, 876, 883, 890, 897, 905, 913, 963, 966, 1716, 1874}}
EXPECTED = {966: "42P20", 1716: "42883"}
TWO_STAGE = """WITH a AS (SELECT i, i AS v FROM generate_series(1,3) i),
b AS (SELECT i, sum(v) OVER (ORDER BY i) AS s FROM a)
SELECT b.s = absent_wfn(v) OVER w FROM a JOIN b ON a.i=b.i WINDOW w AS (ORDER BY a.i)"""
TEMPORAL = """SELECT i, min(i) OVER (ORDER BY i RANGE BETWEEN '2 days' PRECEDING AND '3 days' FOLLOWING) AS m
FROM generate_series(now(),now()+'7 days'::interval,'3 hours') i"""
GROUPED = """SELECT i % 3 AS g, JSON_ARRAYAGG(i ORDER BY i RETURNING jsonb) AS j,
dense_rank() OVER (ORDER BY i % 3) AS r FROM generate_series(1,5) i GROUP BY i % 3"""
# A final True marks a deliberate boundary. Whole rows and possible field-style
# calls need separate resolution. Qualification alone cannot establish an
# ungrouped key. Late frame errors must not hide earlier target errors.
SCOPED = [
    ("SELECT rank() OVER (ORDER BY rank() OVER (ORDER BY missing))", "42P20", False),
    ("SELECT JSON_ARRAYAGG(i ORDER BY i) OVER (PARTITION BY i % 2) FROM generate_series(1,3) i",
     "0A000", False),
]
CONTROLS = SCOPED + [
    (GROUPED, None, False),
    (TEMPORAL, None, False),
    ("SELECT rank() OVER (ORDER BY rank() OVER (ORDER BY length('ab')))", "42P20", False),
    (TWO_STAGE, "42883", False),
    (TWO_STAGE.replace("b.s =", "b.unknown_column ="), "42703", False),
    (TWO_STAGE.replace("absent_wfn(v)", "absent_wfn(missing)"), "42703", False),
    (GROUPED.replace("ORDER BY i % 3", "ORDER BY i % 2"), "42803", False),
    (TEMPORAL.replace("3 hours", "bad interval"), "22007", False),
    (TEMPORAL.replace("2 days", "bad interval"), "22007", False),
    (TWO_STAGE.replace("b.s =", "no_such_alias.s ="), "42P01", False),
    (TWO_STAGE.replace("b.s =", "i =").replace("absent_wfn(v)", "absent_wfn(missing)"), "42702", False),
    (TWO_STAGE.replace("absent_wfn(v)", "absent_wfn(i)"), "42702", False),
    (TWO_STAGE.replace("absent_wfn(v)", "absent_wfn(b.missing)"), "42703", False),
    (TWO_STAGE.replace("absent_wfn(v)", "absent_wfn(z.v)"), "42P01", False),
    (TWO_STAGE.replace("absent_wfn(v)", "absent_wfn(a)"), "42883", True),
    (TWO_STAGE.replace("b.s =", "b.to_json ="), "42883", True),
    (GROUPED.replace("ORDER BY i % 3", "ORDER BY i % 4 DESC").replace("dense_rank", "rank"), "42803", False),
    (GROUPED.replace("ORDER BY i % 3", "ORDER BY i.i % 3"), None, True),
    (TEMPORAL.replace("3 days", "not an interval"), "22007", False),
    (TEMPORAL.replace("3 hours", "not an interval").replace("min(i)", "min(missing)"), "22007", False),
    (TEMPORAL.replace("2 days", "bad interval").replace("min(i)", "min(missing)"), "42703", True),
    ("SELECT sum(i) OVER (ROWS 'bad' PRECEDING) FROM generate_series(1,3) i", "22P02", False),
    ("SELECT row_number() OVER (ORDER BY i GROUPS BETWEEN '1' PRECEDING AND 'bad' FOLLOWING) "
     "FROM generate_series(1,3) i", "22P02", False),
    ("SELECT sum(1) OVER (ORDER BY k RANGE 'bad' PRECEDING) FROM (SELECT NULL::date AS k) d", "22007", False),
    ("SELECT sum(1) OVER (ORDER BY k RANGE 'bad' PRECEDING) FROM (SELECT NULL::int AS k) d", "22P02", False),
    ("SELECT rank() OVER (ORDER BY i ROWS NULL::timestamptz PRECEDING) FROM generate_series(1,3) i", "42804", False),
]


def reviewed(binary):
    pairs = []
    for name, path, _ in vendored_sources():
        if name not in LINES:
            continue
        source = path.read_text()
        for kind, start, end in source_spans(source):
            line = source.count("\n", 0, start) + 1
            if kind != "sql" or line not in LINES[name]:
                continue
            q = source[start:end]
            tag = {"EXPLAIN": "ExplainStmt", "CREATE": "ViewStmt"}.get(q.split()[0].upper(), "SelectStmt")
            pairs.append((tag, q, typed(binary, q)[1], EXPECTED.get(line), False))
    require(len(pairs) == 20 and fingerprint([row[:3] for row in pairs]) == REVIEWED,
            "window source or canonical SQL changed")
    return pairs


def descriptor(columns, native):
    require(native["status"] == "described" and native["parameters"] == [], native)
    require(len(columns) == len(native["columns"]) and all(
        c["name"] == name and same_type(c["type"], t)
        for c, (name, t) in zip(columns, native["columns"])), (columns, native))


def check_one(binary, sql, native, profile, state, deferred):
    model, rendered = typed(binary, sql)
    if deferred:
        require(model["status"] == "unsupported", (sql, model))
        return model, rendered
    require(model["profile"] == profile, (sql, model))
    if state:
        require(model["status"] == "invalid" and model["diagnostic"]["code"] == "postgresql." + state,
                (sql, model, native))
        if state == "42883":
            require(model["refutation"] == "initial-window-call" and model["externalConditions"], model)
        elif profile == INITIAL:
            require(model["refutation"] == "initial-window-column" and model["externalConditions"], model)
    else:
        require(model["status"] == "valid" and model["evidence"] == "declarative-derivation", model)
        descriptor(model["outputColumns"], native)
    result = invoke(binary, ["--assurance", "checked"], sql)
    checked = json.loads(result.stdout)
    status = "rejected" if state else "checked"
    require((result.returncode, checked["status"], checked["profile"]) ==
            (EXIT_CODES[status], status, profile), (sql, checked))
    if state:
        require(checked["diagnostic"]["code"] == model["diagnostic"]["code"], (sql, checked))
    else:
        descriptor(checked["outputColumns"], native)
    return model, rendered


def measured(conn, cache, sql, state):
    native = observe(conn, sql, cache)
    if state:
        require(native == {"status": "prepare_error", "sqlstate": state}, (sql, native))
    else:
        require(native["status"] == "described" and not native["parameters"], (sql, native))
    return native


def check_pair(binary, conn, cache, pair):
    tag, source, canonical, state, deferred = pair
    initial = state in {"42883", "42P01", "42702", "42703"}
    profile = {"ExplainStmt": EXPLAIN, "ViewStmt": VIEW}.get(tag, INITIAL if initial else WINDOW)
    if (source, state, deferred) in SCOPED:
        profile = "sqlean-pg16-query-scopes-v0.1"
    observations = []
    for sql in (source, canonical):
        native = measured(conn, cache, sql, state)
        model, rendered = check_one(binary, sql, native, profile, state, deferred)
        require(rendered == canonical, (sql, rendered, canonical))
        # Parse of a utility command alone does not establish its child descriptor.
        # Isolate and describe each reviewed SELECT without planning or executing it.
        if tag != "SelectStmt":
            child = sql[re.search(r"\bSELECT\b", sql, re.I).start():]
            child_native = measured(conn, cache, child, None)
            check_one(binary, child, child_native, WINDOW, None, False)
            if tag == "ViewStmt":
                require(model["viewTemporary"] and model["viewName"] == "v_window" and
                        model["viewSchema"] == "pg_temp" and not model["viewReplaced"], model)
                descriptor(model["viewColumns"], child_native)
            native["child"] = child_native
        observations.append(native)
    require(observations[0] == observations[1], (source, observations))


def main():
    import psycopg
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", "--sqlean", type=Path, default=EXE)
    parser.add_argument("--local-bin", type=Path, required=True)
    args = parser.parse_args()
    pairs = reviewed(args.binary)
    pairs.extend(("SelectStmt", sql, typed(args.binary, sql)[1], state, defer)
                 for sql, state, defer in CONTROLS)
    with TemporaryDirectory() as temp:
        schema = Path(temp) / "environment.json"
        schema.write_text('{"tables":[]}')
        for _, source, canonical, state, deferred in pairs:
            if state == "42883" or (state in {"42P01", "42702", "42703"} and "WITH" in source.upper()):
                for sql in (source, canonical):
                    model, _ = typed(args.binary, sql, schema)
                    require("refutation" not in model, ("initial assumption escaped into an explicit snapshot", model))
                    if state == "42883" and not deferred:
                        name = "absent_wfn" if source == TWO_STAGE else "sum_int_randomrestart"
                        require(model["status"] == "invalid" and model["diagnostic"]["code"] == "postgresql.42883"
                                and model["externalConditions"] and model["querySource"] ==
                                dict(lookup="routine-or-type", name=name, priorReason="window_query", sqlstate=state),
                                (sql, model))
                    else:
                        require(model["status"] == "unsupported", (sql, model))
    with connection(args) as pg, psycopg.connect(host=pg[pg.index("-h")+1], user=pg[pg.index("-U")+1],
                                                dbname="postgres", autocommit=True) as conn:
        require(conn.info.server_version == 160015, "PostgreSQL 16.15 required")
        cache = {}
        for pair in pairs:
            check_pair(args.binary, conn, cache, pair)
    print(f"PASS: 20 upstream expression windows and {len(CONTROLS)} controls, "
          f"{2 * len(pairs)} source/canonical Parse/Describe comparisons plus SELECT children")


if __name__ == "__main__":
    main()
