#!/usr/bin/env python3
"""Cursor phase priority, specialized child descriptors and ordinal bounds on isolated PG 16.15."""
import argparse
from collections import Counter
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

import psycopg

from psycopg.types.numeric import Int4

from check_address_production_pairs_cli import digest
from check_assurance_cli import EXE, EXIT_CODES
from check_cursor_cli import ROOT, TABLES, initial
from check_cursor_ordinals_cli import observe
from check_cursor_requirements_cli import samples
from check_definition_prerequisites_cli import direct
from check_domain_production_pairs_cli import typed
from check_initial_database_transitions_cli import local_cluster
from check_postgresql_grammar_cli import require
from check_session_setting_pairs_cli import snapshot

# The failed-transaction cohort includes one comma-separated DECLARE.
LEGACY_REVIEWED = "59c399723b2a45bc5b52af5b6c920e569f0b42f18234447df1651261f1699d19"
REVIEWED = "eee04442fad927c123130dee7419c69a7fa75a48b838d44e0a7e6ded72c7bcf4"
AGGREGATES = [
    "SELECT count(*) FROM people",
    "SELECT sum(id) AS total FROM people",
    "SELECT max(id),min(id),avg(id),count(id) FROM people",
    "SELECT count(*) FILTER (WHERE id > 1) FROM people",
    "SELECT count(*) FROM people WHERE FALSE",
    "SELECT sum(id) FROM people GROUP BY id",
    "SELECT id, count(*) FROM people GROUP BY id ORDER BY id",
    "SELECT id, count(*) FROM people GROUP BY id HAVING count(*) > 1",
    "SELECT sum(id) AS t FROM people HAVING FALSE",
    "SELECT sum(id) AS t FROM people LIMIT 1 OFFSET 1",
    "SELECT count(*)",
    "SELECT count(*) FROM (SELECT id FROM people) AS t",
    "SELECT sum(n) FROM (SELECT count(*) AS n FROM people) AS t",
]
OTHERS = [
    "SELECT unnest(ARRAY[1,2]) AS n",
    "SELECT generate_series(1,3) AS i",
    "SELECT row_number() OVER (ORDER BY id) AS rn FROM people",
    "SELECT id, rank() OVER (ORDER BY id) AS rn FROM people",
    "SELECT count(*) OVER () FROM people",
    "SELECT p.id FROM people p WHERE EXISTS (SELECT 1 FROM people x WHERE x.id=p.id)",
]
TYPES = {"int32": 23, "bigint": 20, "numeric": 1700}


def corpus():
    rows = []
    for line in (ROOT / "fixtures/statement_families/concrete.jsonl").read_text().splitlines():
        row = json.loads(line)
        if row["grammar_family"] in {"DeclareCursorStmt", "FetchStmt", "ClosePortalStmt"}:
            require(row["sql"] == row["raw_sql"], "rewritten cursor input")
            rows.append(row["sql"])
    require(len(rows) == 131, "cursor corpus drift")
    return rows


def phase_error(db, q):
    try:
        db.execute(q)
        return "00000"
    except psycopg.Error as exc:
        return exc.sqlstate


def phases(args, path, db, seen):
    state = snapshot(db, args.local_bin)
    base = dict(database="postgres", schemas=["public", "pg_catalog"], searchPath=["pg_catalog", "public"],
                constraints=[], relations=[])
    common, upstream = samples(), corpus()
    errors = 0
    for phase, queries, env in [
        ("failed", upstream, dict(tables=[], sessionSettings=dict(state, phase="failed"))),
        ("failed", common, dict(tables=[], transactionControl=dict(base, transaction="failed"))),
        ("idle", common, dict(tables=[], transactionControl=dict(base, transaction="idle"))),
    ]:
        left = typed(args.binary, path, queries, env)
        right = typed(args.binary, path, [x["canonical"] for x in left], env)
        cases = {}
        if phase == "failed":
            db.execute("BEGIN")
            require(phase_error(db, "SELECT 1/0") == "22012", "expected failed transaction")
        try:
            for q, a, b in zip(queries, left, right, strict=True):
                doc, form = a["static"], a["canonical"]
                require(doc == b["static"] and a["ast"] == b["ast"] and form == b["canonical"], q)
                cmd = q.upper().split()
                conflict = ("SCROLL" in cmd and cmd.count("SCROLL") == 2 and cmd.count("NO") == 1) or (
                    "ASENSITIVE" in cmd and "INSENSITIVE" in cmd)
                prior = "42P11" if conflict else "42601" if "INTO" in cmd else None
                if phase == "failed":
                    code = "25P02"
                elif prior:
                    code = prior
                elif q == "CLOSE ALL":
                    code = "00000"
                elif q.startswith("DECLARE") and "WITH HOLD" not in q:
                    code = "25P01"
                else:
                    code = None
                if code:
                    require(phase_error(db, q) == phase_error(db, form) == code, (q, phase, code))
                if prior:
                    errors += int(prior != code)
                else:
                    seen.append(("phase", phase, q, form, code))
                expected = prior if args.baseline else code
                if expected is None:
                    require(doc["status"] == "unsupported" and doc["diagnostic"]["code"] == "cursor_environment",
                            (q, phase, doc))
                elif expected == "00000":
                    require(doc["status"] == "valid" and doc["staticContract"]["effect"] == "close-all", doc)
                else:
                    require(doc["status"] == "invalid" and doc["diagnostic"]["code"] == "postgresql." + expected,
                            (q, phase, expected, doc))
                if not args.baseline and code in {"25P01", "25P02", "00000"}:
                    require(doc["staticContract"]["phase"] == phase and
                            doc["staticContract"]["resolution"] == "transaction-phase"
                            and "outputCursorState" not in doc, (q, doc))
                cases.setdefault((cmd[0], prior, code), ((len(cases), q, form), doc))
        finally:
            if phase == "failed":
                db.execute("ROLLBACK")
        direct(args.binary, path, [p for p, _ in cases.values()], [d for _, d in cases.values()])
    # Missing columns fail during analysis. The idle block check comes
    # later, while an aborted transaction blocks analysis altogether.
    invalid = "DECLARE c CURSOR FOR SELECT missing"
    for phase, code in [("idle", "42703"), ("failed", "25P02")]:
        if phase == "failed":
            db.execute("BEGIN")
            require(phase_error(db, "SELECT 1/0") == "22012", phase)
        try:
            require(phase_error(db, invalid) == code, (phase, invalid))
        finally:
            if phase == "failed":
                db.execute("ROLLBACK")
        env = dict(tables=[], transactionControl=dict(base, transaction=phase))
        r, = typed(args.binary, path, [invalid], env)
        doc = r["static"]
        if args.baseline or phase == "idle":
            require(doc["status"] == "unsupported", (phase, doc))
        else:
            require(doc["status"] == "invalid" and doc["diagnostic"]["code"] == "postgresql.25P02", doc)
    require(errors == 5, ("diagnostic corrections", errors))
    for bad in [dict(transactionControl=dict(base, transaction="failed", schemas=[])),
                dict(sessionSettings=dict(state, phase="unknown")),
                dict(sessionSettings=dict(state, phase="failed"), cursorPortals={}),
                dict(sessionSettings=dict(state, phase="failed"), transactionControl=dict(base, transaction="idle"))]:
        r, = typed(args.binary, path, ["FETCH c"], dict(tables=[], **bad))
        require(r["static"]["status"] == "unsupported", ("phase evidence", r))


def reply(args, path, env, text, tier="contract", params=None):
    path.write_text(json.dumps(env))
    flags = ["--param-types", "int"] if params else []
    proc = subprocess.run([args.binary, "--assurance", tier, "--schema", path, *flags], text=True, input=text,
                          capture_output=True, timeout=30)
    result = json.loads(proc.stdout)
    require(proc.returncode == EXIT_CODES[result["status"]] and not proc.stderr, (text, result))
    return result


def descriptors(args, path, db, seen):
    env = dict(tables=TABLES, cursorState=initial())
    number = "SELECT count(*) AS n FROM people WHERE id > $1"
    for scroll in ["SCROLL", "NO SCROLL"]:
        for query in AGGREGATES + OTHERS + ["SELECT count(missing) FROM people", number]:
            decl = f"DECLARE c {scroll} CURSOR FOR {query}"
            original, = typed(args.binary, path, [decl], env)
            canonical = original["canonical"]
            rendered, = typed(args.binary, path, [canonical], env)
            require(original["ast"] == rendered["ast"] and rendered["canonical"] == canonical, decl)
            parameterized = query == number
            if not parameterized:
                for item in (original, rendered):
                    status = "invalid" if "missing" in query else "valid"
                    require(item["static"]["status"] == ("unsupported" if args.baseline else status), item)
            for q in (decl, canonical):
                with db.transaction(force_rollback=True):
                    try:
                        if parameterized:
                            db.execute(q.replace("$1", "%b"), (Int4(2),), prepare=False)
                        else:
                            db.execute(q)
                        status = "00000"
                        cur = db.execute("FETCH ALL FROM c")
                        columns = [(col.name, col.type_code) for col in cur.description]
                        count = cur.rowcount
                    except psycopg.Error as exc:
                        status, columns, count = exc.sqlstate, [], None
                require(status == ("42703" if "missing" in query else "00000"), (q, status))
                for tier in ["contract", "checked"]:
                    doc = reply(args, path, env, q, tier, parameterized)
                    if args.baseline:
                        require(doc["status"] == "unsupported", (q, doc))
                        continue
                    if status == "42703":
                        require(doc["status"] == ("invalid" if tier == "contract" else "rejected") and
                                doc["diagnostic"]["code"] == "column_binding", (q, doc))
                        continue
                    good = "valid" if tier == "contract" else "checked"
                    require(doc["status"] == good, (q, doc))
                    state = doc["outputCursorState"]
                    entry, = state["cursors"]
                    require(entry["position"] == "before" and entry["scrollable"] == (scroll == "SCROLL")
                            and entry["parameterTypes"] == ("int" if parameterized else ""), entry)
                    if query == "SELECT count(*) FROM people WHERE FALSE":
                        first_row = reply(args, path, dict(env, cursorState=state), "FETCH NEXT c", tier)
                        require(count == 1 and first_row["status"] == good and
                                first_row["outputCursorState"]["cursors"][0]["position"] == "onRow", first_row)
                    fetch = reply(args, path, dict(env, cursorState=state), "FETCH ALL c", tier)
                    require(fetch["status"] == good and fetch["outputColumns"] == entry["outputColumns"]
                            and [(x["name"], TYPES[x["type"]]) for x in fetch["outputColumns"]] == columns
                            and fetch["outputCollations"] == entry["outputCollations"]
                            and fetch["outputCursorState"]["cursors"][0]["position"] == "after", (q, columns, fetch))
                if q == decl:
                    first = status, columns, count
                require((status, columns, count) == first, (decl, first, columns))
            seen.append(("descriptor", decl, canonical, columns, count, status))


def bounds(args, path, db, seen):
    env = dict(tables=TABLES, cursorState=initial())
    queries = [
        ("SELECT id FROM people WHERE FALSE", 0), ("SELECT 1 AS id UNION ALL SELECT 2", 2),
        ("SELECT id FROM people ORDER BY id LIMIT 0", 0), ("SELECT DISTINCT id FROM people LIMIT 1", 1),
        ("SELECT id FROM people ORDER BY id LIMIT 2", 2),
        ("SELECT id FROM people WHERE id > 2 ORDER BY id LIMIT 5", 5),
        ("SELECT id FROM people WHERE id > 8 ORDER BY id LIMIT 2", 2),
    ]
    for source, limit in queries:
        decl = "DECLARE c NO SCROLL CURSOR FOR " + source
        opened, = typed(args.binary, path, [decl], env)
        form = opened["canonical"]
        entry, = opened["static"]["outputCursorState"]["cursors"]
        actual = db.execute(source).fetchall()
        for pos in ["after", "unknown"] + (["onRow"] if actual else []):
            target = limit + (1 if pos == "onRow" else 2)
            setup = {"after": ["MOVE ALL c"], "unknown": ["", "MOVE 1 c", "MOVE ALL c"], "onRow": ["MOVE 1 c"]}[pos]
            state = initial()
            state["cursors"] = [dict(entry, position=pos)]
            for op in ["FETCH", "MOVE"]:
                q = f"{op} ABSOLUTE {target} FROM c"
                data = dict(env, cursorState=state)
                a, = typed(args.binary, path, [q], data)
                c, doc = a["canonical"], a["static"]
                b, = typed(args.binary, path, [c], data)
                require(doc == b["static"] and a["ast"] == b["ast"], (q, c, doc))
                direct(args.binary, path, [(0, q, c)], [doc])
                for start in setup:
                    for begin, text in [(decl, q), (form, c)]:
                        code, cols, point = observe(db, [begin] + ([start] if start else []), text)
                        require(code == "00000" and point == (0, 0)
                                and cols == ([("id", 23)] if op == "FETCH" else []), (begin, start, text, code, point))
                if args.baseline:
                    require(doc["status"] == "unsupported" and doc["diagnostic"]["code"] == "cursor_scroll_evidence",
                            (decl, state, doc))
                else:
                    require(doc["status"] == "valid" and
                            doc["outputCursorState"]["cursors"][0]["position"] == "after", (decl, q, doc))
                seen.append(("bound", decl, pos, q, c, "00000"))
        if not args.baseline:
            for change in (dict(rowCount=limit + 1), dict(position="onRow", rowNumber=limit + 1)):
                rejected = reply(args, path, dict(env, cursorState=dict(initial(), cursors=[dict(entry, **change)])),
                                 "FETCH NEXT c")
                require(rejected["diagnostic"]["code"] == "environment.cursorState", rejected)
    # A peer group may exceed the FETCH count. A current row at the
    # requested ordinal would make a forward-only refetch illegal.
    for suffix in ["ORDER BY id LIMIT 2", "ORDER BY id FETCH FIRST 1 ROW WITH TIES"]:
        q = "DECLARE c NO SCROLL CURSOR FOR SELECT id FROM people " + suffix
        state = reply(args, path, env, q)["outputCursorState"]
        state["cursors"][0]["position"] = "unknown"
        doc = reply(args, path, dict(env, cursorState=state), "FETCH ABSOLUTE 3 c")
        require(doc["status"] == "unsupported", (suffix, doc))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--local-bin", type=Path, required=True)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--baseline", action="store_true")
    args = parser.parse_args()
    seen = []
    with TemporaryDirectory() as directory, local_cluster(args.local_bin) as db:
        path = Path(directory) / "schema.json"
        phases(args, path, db, seen)
        db.execute("CREATE TABLE people(id integer NOT NULL)")
        db.execute("INSERT INTO people VALUES (1),(2),(3),(4)")
        descriptors(args, path, db, seen)
        bounds(args, path, db, seen)
    native = Counter(row[-1] for row in seen if row[-1])
    kinds = Counter(row[0] for row in seen)
    print("Cursor sessions", len(seen), dict(sorted(native.items())), "open", len(seen) - sum(native.values()),
          "corrections", 5, "groups", dict(sorted(kinds.items())), digest(seen))
    require(digest(seen) == (LEGACY_REVIEWED if args.baseline else REVIEWED), "cursor coverage drift")


if __name__ == "__main__":
    main()
