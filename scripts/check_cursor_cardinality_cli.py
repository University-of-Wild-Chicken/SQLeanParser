#!/usr/bin/env python3
"""Check cursor row bounds and set descriptors on private PostgreSQL 16.15 portals."""
import argparse
from collections import Counter
from pathlib import Path
from tempfile import TemporaryDirectory

import psycopg

from check_address_production_pairs_cli import digest
from check_assurance_cli import EXE
from check_cursor_cli import TABLES, initial
from check_cursor_ordinals_cli import observe
from check_cursor_session_cli import TYPES, reply
from check_definition_prerequisites_cli import direct
from check_domain_production_pairs_cli import typed
from check_initial_database_transitions_cli import local_cluster
from check_postgresql_grammar_cli import require
from check_role_prerequisites_cli import paired


def movement_sources():
    # Bounds below are expectations, never supplied to the checker.
    for left, right, a, b in (
        ("SELECT 1 AS i", "SELECT 1 AS i", 1, 1),
        ("VALUES (1),(2),(1)", "VALUES (2),(3)", 3, 2),
        ("VALUES (1),(2)", "VALUES (1),(1),(1)", 2, 3),
        ("SELECT id FROM people LIMIT 3", "SELECT id FROM people LIMIT 4", 3, 4),
    ):
        low = int("people" not in left)
        for op, minimum, maximum in (
            ("UNION", low, a+b), ("EXCEPT", 0, a), ("EXCEPT ALL", 0, a),
            ("INTERSECT", 0, min(a, b)), ("INTERSECT ALL", 0, min(a, b)),
        ):
            yield f"({left}) {op} ({right})", minimum, maximum
    for op in ("INTERSECT", "INTERSECT ALL"):
        yield f"SELECT id FROM people {op} SELECT 1 AS id", 0, 1
        yield f"SELECT 1 AS id {op} SELECT id FROM people", 0, 1
    for op in ("UNION", "UNION ALL"):
        yield f"SELECT 1 AS id {op} SELECT id FROM people", 1, None
    yield "SELECT 1 AS id EXCEPT SELECT id FROM people", 0, 1
    yield "(SELECT id FROM people LIMIT 3) UNION ALL (SELECT id FROM people LIMIT 4)", 0, 7
    for source, low, cap in (
        ("(VALUES (1),(1),(2)) AS t(i)", 1, 3),
        ("(SELECT id AS i FROM people LIMIT 2) t", 0, 2),
        ("(SELECT id AS i FROM people WHERE FALSE) t", 0, 0),
    ):
        for columns, suffix, floor, upper in (
            ("DISTINCT i", "", low, cap), ("i", "WHERE i > 2", 0, cap),
            ("i", "GROUP BY i", low, cap), ("count(*) AS n", "GROUP BY i", low, cap),
            ("count(*) AS n", "HAVING count(*) > 1", 0, 1),
            ("i", "ORDER BY i FETCH FIRST 1 ROW WITH TIES", low, cap),
            ("DISTINCT ON (i) i", "ORDER BY i", low, cap),
            ("i", "ORDER BY i OFFSET 1 ROWS FETCH FIRST 1 ROW WITH TIES", 0, max(cap-1, 0)),
            ("count(*)", "GROUP BY i HAVING count(*) > 1", 0, cap),
        ):
            yield f"SELECT {columns} FROM {source} {suffix}".strip(), floor, upper
    for kind in ("CROSS", "INNER", "LEFT", "RIGHT", "FULL"):
        condition = "" if kind == "CROSS" else " ON t.i = u.j"
        q = f"SELECT i,j FROM (VALUES (1),(1),(2)) AS t(i) {kind} JOIN (VALUES (2),(3)) AS u(j){condition}"
        yield q, 6 if kind == "CROSS" else 0, 6 if kind in ("CROSS", "INNER") else 11
    yield "SELECT DISTINCT 1 AS i", 1, 1
    yield "SELECT DISTINCT id FROM people WHERE FALSE", 0, 0
    yield "SELECT count(*) FROM people HAVING count(*) > 1", 0, 1
    yield "SELECT 1 AS i UNION ALL SELECT 2 UNION ALL SELECT 3", 3, 3
    yield "SELECT 1 AS i UNION SELECT 2 UNION SELECT 3 OFFSET 2", 0, 1
    yield "SELECT id FROM people ORDER BY id FETCH FIRST 0 ROWS WITH TIES", 0, 0
    yield "SELECT * FROM (SELECT 1 AS i UNION ALL SELECT 2) t", 2, 2


def declarations():
    for target in ("count(*)", "sum(id)", "max(id)"):
        left = f"SELECT {target} AS n FROM people"
        yield f"SELECT DISTINCT {target} AS n FROM people", None
        for op in ("UNION", "UNION ALL", "INTERSECT", "INTERSECT ALL", "EXCEPT", "EXCEPT ALL"):
            yield f"({left}) {op} (SELECT 1 AS n)", None
        yield f"SELECT NULL UNION ALL {left}", None
        yield f"SELECT '2' AS n UNION {left}", None
        yield f"({left}) EXCEPT SELECT 1, 2", ("42601", "set_width")
        yield f"({left}) UNION SELECT true", ("42804", "set_common_type")
        yield f"({left}) UNION SELECT 'bad'", ("22P02", "postgresql.22P02")


def native(db, sql):
    with db.transaction(force_rollback=True):
        try:
            db.execute(sql)
            rows = db.execute("FETCH ALL c")
            return "00000", [(c.name, c.type_code) for c in rows.description], len(rows.fetchall())
        except psycopg.Error as exc:
            return exc.sqlstate, None, None


def declare(args, db, path, query, comparison=False, error=None):
    env = dict(tables=TABLES, cursorState=initial())
    decl = f"DECLARE c NO SCROLL CURSOR FOR {query}"
    original, = typed(args.binary, path, [decl], env)
    form = original["canonical"]
    other, = typed(args.binary, path, [form], env)
    require(original["ast"] == other["ast"] and other["canonical"] == form, decl)
    observed = native(db, decl)
    state, columns, size = observed
    require(observed == native(db, form) and state == (error[0] if error else "00000"), (decl, observed))
    for doc in (original["static"], other["static"]):
        if comparison and args.baseline:
            require(doc["status"] == "unsupported", (decl, doc))
        elif error:
            require(doc["status"] == "invalid" and doc["diagnostic"]["code"] == error[1]
                    and "outputCursorState" not in doc, (decl, doc))
        else:
            require(doc["status"] == "valid", (decl, doc))
            entry, = doc["outputCursorState"]["cursors"]
            require(entry["position"] == "before" and entry["scrollable"] is False
                    and [(c["name"], TYPES[c["type"]]) for c in entry["outputColumns"]] == columns, (decl, entry))
    if comparison:
        form = form.removesuffix(";")
        direct(args.binary, path, [(0, decl, decl), (1, form, form)], [original["static"], other["static"]])
    return decl, form, observed, original["static"].get("outputCursorState")


def movements(args, db, path, query, lower, upper, seen):
    decl, form, (_, columns, size), saved = declare(args, db, path, query)
    require(lower <= size and (upper is None or size <= upper), (query, lower, upper, size))
    entry, = saved["cursors"]
    for position in ("after", "unknown", "onRow"):
        if position == "onRow" and not size:
            continue
        targets = []
        if upper is not None:
            targets.append((upper + (1 if position == "onRow" else 2), "00000"))
        if lower and position == "after":
            targets.append((lower + 1, "55000"))
        if not targets:
            continue
        env = dict(tables=TABLES, cursorState=dict(saved, cursors=[dict(entry, position=position)]))
        commands = [(f"{op} ABSOLUTE {target} FROM c", code)
                    for target, code in targets for op in ("FETCH", "MOVE")]
        forms, docs = paired(args.binary, path, env, [q for q, _ in commands])
        for (sql, code), canonical, doc in zip(commands, forms, docs, strict=True):
            direct(args.binary, path, [(0, sql, canonical)], [doc])
            starts = {"after": ["MOVE ALL c"], "onRow": ["MOVE 1 c"],
                      "unknown": ["", "MOVE 1 c", "MOVE ALL c"]}[position]
            for start in starts:
                for opened, text in ((decl, sql), (form, canonical)):
                    obs = observe(db, [opened] + ([start] if start else []), text)
                    expected = (code, columns if sql.startswith("FETCH") else [], (0, 0))
                    require(obs == (expected if code == "00000" else (code, None, None)), (decl, start, sql, obs))
            if args.baseline:
                require(doc["status"] == "unsupported" and doc["diagnostic"]["code"] == "cursor_scroll_evidence",
                        (decl, position, sql, doc))
            elif code == "55000":
                require(doc["status"] == "invalid" and doc["diagnostic"]["code"] == "cursor_no_scroll"
                        and "outputCursorState" not in doc, (decl, sql, doc))
            else:
                require(doc["status"] == "valid" and doc["outputColumns"] ==
                        (entry["outputColumns"] if sql.startswith("FETCH") else [])
                        and doc["outputCursorState"]["cursors"] == [dict(entry, position="after")], (decl, sql, doc))
            seen.append(("scan", decl, form, position, sql, canonical, size, code))


def controls(args, db, path):
    # The same portal description can admit both a forward move and a
    # mandatory rewind. In particular WITH TIES can extend a one-row page.
    cases = [
        ("SELECT id FROM people INTERSECT SELECT 1", 2),
        ("SELECT DISTINCT id FROM people", 3),
        ("SELECT id FROM people GROUP BY id", 3),
        ("SELECT id FROM people ORDER BY id FETCH FIRST 1 ROW WITH TIES", 3),
        ("SELECT count(*) FROM people HAVING count(*) > 1", 2),
        ("SELECT 1 AS i EXCEPT SELECT id FROM people", 2),
    ]
    for query, target in cases:
        decl, form, _, saved = declare(args, db, path, query)
        saved["cursors"][0]["position"] = "after"
        q = f"FETCH ABSOLUTE {target} FROM c"
        (rendered,), (doc,) = paired(args.binary, path, dict(tables=TABLES, cursorState=saved), [q])
        require(doc["status"] == "unsupported" and doc["diagnostic"]["code"] == "cursor_scroll_evidence",
                (decl, doc))
        outcomes = set()
        for empty in (False, True):
            with db.transaction(force_rollback=True):
                if empty:
                    db.execute("DELETE FROM people")
                a = observe(db, [decl, "MOVE ALL c"], q)
                require(a == observe(db, [form, "MOVE ALL c"], rendered), (decl, a))
                outcomes.add(a[0])
        require(outcomes == {"00000", "55000"}, (decl, outcomes))
    if not args.baseline:
        _, _, _, state = declare(args, db, path, "SELECT 1 AS i UNION SELECT 1 AS i")
        entry, = state["cursors"]
        for change in [dict(rowCount=0), dict(rowCount=3), dict(position="onRow", rowNumber=3),
                       dict(position="after", positionLimit=1)]:
            env = dict(tables=TABLES, cursorState=dict(state, cursors=[dict(entry, **change)]))
            doc = reply(args, path, env, "FETCH NEXT FROM c")
            require(doc["diagnostic"]["code"] == "environment.cursorState", (change, doc))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--local-bin", required=True)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--baseline", action="store_true")
    args = parser.parse_args()
    seen = []
    with TemporaryDirectory() as directory, local_cluster(args.local_bin) as db:
        path = Path(directory) / "schema.json"
        db.execute("CREATE TABLE people(id integer NOT NULL)")
        db.execute("INSERT INTO people VALUES (1),(1),(2),(3)")
        controls(args, db, path)
        for q, error in declarations():
            decl, form, (state, columns, size), _ = declare(args, db, path, q, True, error)
            seen.append(("declaration", decl, form, columns, size, state))
        for query, minimum, maximum in movement_sources():
            movements(args, db, path, query, minimum, maximum, seen)
    counts = Counter(row[-1] for row in seen)
    require(len(seen) == len(set(map(str, seen))) == 418
            and counts == {"00000": 381, "22P02": 3, "42601": 3, "42804": 3, "55000": 28}
            and digest(seen) == "68378407260de529e9a42548f09dfc3e694baa8a6de5cca79490fd5ae4fbb713",
            (len(seen), counts, digest(seen)))
    print("Cursor cardinality", len(seen), dict(sorted(counts.items())), digest(seen))


if __name__ == "__main__":
    main()
