#!/usr/bin/env python3
"""Check phase and pg_cursors evidence without saved SQL, positions or result metadata."""
import argparse
from collections import Counter
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from check_assurance_cli import EXE, EXIT_CODES
from check_cursor_requirements_cli import samples, declaration
from check_domain_production_pairs_cli import typed
from check_initial_database_transitions_cli import local_cluster
from check_postgresql_grammar_cli import require


def portals(conn, active=True, read_only=False):
    rows = conn.execute("SELECT name, is_scrollable FROM pg_cursors WHERE name <> '' ORDER BY name").fetchall()
    return dict(tables=[], cursorPortals=dict(active=active, readOnly=read_only,
                cursors=[dict(name=n, scrollable=b) for n, b in rows]))


def observe(conn, text, move, scroll, env):
    import psycopg
    with conn.transaction(force_rollback=True):
        conn.execute("DECLARE other CURSOR FOR SELECT 1")
        if scroll:
            conn.execute(declaration(scroll))
        require(portals(conn) == env, env)
        if move:
            conn.execute(move)
        try:
            q = conn.execute(text, prepare=False)
            cols = [(c.name, c.type_code) for c in q.description or []]
            return "00000", cols, [row["name"] for row in portals(conn)["cursorPortals"]["cursors"]]
        except psycopg.Error as error:
            return error.sqlstate, [], []


def check(binary, path, sql, doc):
    result = subprocess.run([binary, "--assurance", "checked", "--schema", path],
                            text=True, input=sql, capture_output=True, timeout=30)
    status = {"invalid": "rejected", "valid": "checked"}.get(doc["status"], doc["status"])
    expected = dict(doc, assurance="executable", status=status)
    if status == "checked":
        expected["evidence"] = "checker-acceptance"
        if "outputColumns" in doc:
            expected["typePrecision"] = "family"
    require(result.returncode == EXIT_CODES[status] and json.loads(result.stdout) == expected, (sql, doc, result))


def compare(binary, conn, path, texts, scroll, baseline):
    counts = Counter()
    with conn.transaction(force_rollback=True):
        conn.execute("DECLARE other CURSOR FOR SELECT 1")
        if scroll:
            conn.execute(declaration(scroll))
        env = portals(conn)
        require([c["name"] for c in env["cursorPortals"]["cursors"]] ==
                (["other", "witness_1"] if scroll else ["other"]), env)
    left = typed(binary, path, texts, env)
    forms = [r["canonical"] for r in left]
    right = typed(binary, path, forms, env)
    for sql, form, a, b in zip(texts, forms, left, right, strict=True):
        doc = a["static"]
        require(doc == b["static"] and a["ast"] == b["ast"], (sql, a, b))
        command = doc["staticContract"]["command"]
        if "excluded" in doc["staticContract"]:
            require(doc["status"] == "invalid", (sql, doc))
            continue
        if baseline:
            require(doc["status"] == "unsupported", (sql, doc))
            counts["deferred"] += 1
            continue
        require("outputCursorState" not in doc, (sql, doc))
        for q in (sql, form):
            check(binary, path, q, doc)
        outcomes = set()
        for move in (["", "MOVE NEXT FROM witness_1", "MOVE ALL FROM witness_1"] if scroll else [""]):
            seen = observe(conn, sql, move, scroll, env)
            require(seen == observe(conn, form, move, scroll, env), (sql, form, seen))
            code, cols, names = seen
            outcomes.add(code)
            if code == "00000":
                require(cols == ([("i", 23)] if command == "fetch" else []), (sql, cols))
                expected = [] if command == "close-all" else ["other"] if command == "close" else ["other","witness_1"]
                require(names == expected, (sql, names))
        if len(outcomes) > 1:
            require(outcomes == {"00000","55000"} and doc["status"] == "unsupported", (sql, outcomes, doc))
            counts["conditional"] += 1
        elif "00000" in outcomes:
            require(doc["status"] == "valid", (sql, doc))
            if command == "fetch":
                require(doc["staticContract"]["returnsPortalColumns"] and
                        doc["staticContract"]["requiresPortal"] == "witness_1" and
                        "outputColumns" not in doc and "outputCollations" not in doc, doc)
            else:
                require(doc["outputColumns"] == doc["outputCollations"] == [], doc)
            counts["accepted"] += 1
        else:
            code, = outcomes
            require(doc["status"] == "invalid" and doc["diagnostic"]["code"] == "postgresql." + code,
                    (sql, code, doc))
            counts[code] += 1
    return counts


def guards(binary, conn, path):
    env = portals(conn, False)
    for text, code in [("DECLARE h CURSOR FOR SELECT 1","25P01"),
                       ("DECLARE h CURSOR WITH HOLD FOR SELECT 1","00000")]:
        item, = typed(binary, path, [text], env)
        for sql in (text, item["canonical"]):
            import psycopg
            try:
                conn.execute(sql)
                actual = "00000"
                conn.execute("CLOSE h")
            except psycopg.Error as exc:
                actual = exc.sqlstate
            doc = item["static"]
            require(actual == code and (doc["status"] == "valid" if code == "00000" else
                    doc["diagnostic"]["code"] == "postgresql." + code), (sql, doc, actual))
            check(binary, path, sql, doc)
    r = dict(name="c", scrollable=True)
    for rows in ([r,r], [dict(r, name="")], [dict(r, scrollable=None)], [dict(r, extra=True)]):
        data = dict(env, cursorPortals=dict(env["cursorPortals"], cursors=rows))
        item, = typed(binary, path, ["CLOSE ALL"], data)
        require(item["static"]["status"] == "invalid" and
                item["static"]["diagnostic"]["code"] == "environment.cursorPortals", item)
    for data in (dict(env, unrelated=[]), dict(tables=[], rawModeVariables=["x"])):
        item, = typed(binary, path, ["CLOSE ALL"], data)
        require(item["static"]["status"] == "unsupported", item)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--local-bin", required=True)
    parser.add_argument("--baseline", action="store_true")
    args = parser.parse_args()
    counts = Counter()
    with local_cluster(args.local_bin) as db, TemporaryDirectory() as tmp:
        require(db.execute("SHOW server_version_num").fetchone() == ("160015",), "expected PG16.15")
        path = Path(tmp) / "schema.json"
        for kind in ("", "SCROLL", "NO SCROLL"):
            counts.update(compare(args.binary, db, path, samples(), kind, args.baseline))
        if not args.baseline:
            guards(args.binary, db, path)
    print("Named cursor operations in three partial inventories", counts)
    expected = {"deferred": 270} if args.baseline else {
        "accepted": 124, "42P03": 60, "34000": 59, "55000": 19, "conditional": 8}
    require(counts == expected, counts)


if __name__ == "__main__":
    main()
