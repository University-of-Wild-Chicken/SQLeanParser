#!/usr/bin/env python3
"""Compare cursor movements, exact positions and scroll requirements with PostgreSQL 16.15."""
import argparse
from collections import Counter
from functools import lru_cache
import json
from pathlib import Path
from tempfile import TemporaryDirectory

import psycopg

from check_assurance_cli import EXIT_CODES, invoke
from check_initial_database_transitions_cli import local_cluster
from check_postgresql_grammar_cli import require
from check_procedure_call_cli import canonical
from check_cursor_cli import TABLES, initial

render = lru_cache(None)(canonical)


def model(path, sql, state, tables=False):
    path.write_text(json.dumps(dict(tables=TABLES if tables else [], cursorState=state)))
    run = invoke(["--schema", str(path), "--assurance", "contract"], stdin=sql)
    result = json.loads(run.stdout)
    require(run.returncode == EXIT_CODES[result["status"]], (sql, result))
    return result


def accept(result):
    require(result["status"] == "valid", result)
    return result["outputCursorState"]


def failure(result, status, code):
    require(result["status"] == status and result["diagnostic"]["code"] == code and
            "outputCursorState" not in result, result)


def check_position(state, size, expected):
    entry, = state["cursors"]
    label = "before" if expected == 0 else "after" if expected == size + 1 else "onRow"
    require(entry["position"] == label and
            entry.get("rowNumber") == (expected if label == "onRow" else None), (size, expected, entry))


def query(size):
    if not size:
        return "SELECT 1 AS i WHERE FALSE"
    if size == 1:
        return "SELECT 1 AS i"
    rows = ",".join(f"({i})" for i in range(1, size + 1))
    return f"SELECT i FROM (VALUES {rows}) t(i) ORDER BY i"


def observe(conn, setup, sql):
    with conn.transaction(force_rollback=True):
        for text in setup:
            conn.execute(text)
        try:
            c = conn.execute(sql)
        except psycopg.Error as exc:
            return exc.sqlstate, None, None
        columns = [(d.name, d.type_code) for d in c.description or ()]
        here = conn.execute("MOVE FORWARD 0 FROM c").rowcount
        remaining = conn.execute("MOVE ALL FROM c").rowcount
        return "00000", columns, (here, remaining)


def matrix(conn, path, spelling):
    counts = Counter()
    for size in [0, 1, 2, 5]:
        declaration = spelling("DECLARE c NO SCROLL CURSOR FOR " + query(size))
        start = accept(model(path, declaration, initial()))
        for pos in range(size + 2):
            setup = [declaration]
            state = start
            if pos:
                setup.append(spelling(f"MOVE FORWARD {pos} FROM c"))
                state = accept(model(path, setup[-1], start))
            check_position(state, size, pos)
            for operation in ["FETCH", "MOVE"]:
                for target in [*range(size + 3), 2147483647, -1, None]:
                    direction = "RELATIVE 0" if target is None else f"ABSOLUTE {target}"
                    text = spelling(f"{operation} {direction} FROM c")
                    code, columns, placement = observe(conn, setup, text)
                    result = model(path, text, state)
                    counts[code] += 1
                    if code == "55000":
                        failure(result, "invalid", "cursor_no_scroll")
                        continue
                    require(code == "00000", (setup, text, code))
                    end = pos if target is None else min(target, size + 1)
                    require(placement == (int(0 < end <= size), max(0, size - end)),
                            (setup, text, end, placement))
                    check_position(accept(result), size, end)
                    require(columns == ([("i", 23)] if operation == "FETCH" else []) and
                            [(c["name"], c["type"]) for c in result["outputColumns"]] ==
                            [(n, "int32") for n, _ in columns], (text, columns, result))
    return counts


def sequences(conn, path, spelling):
    steps = 0
    for size in [0, 1, 2, 5]:
        source = "VALUES (1), (2), (3), (4), (5), (6) LIMIT " + str(size) + " OFFSET 1"
        decl = spelling("DECLARE c SCROLL CURSOR FOR " + source)
        state = accept(model(path, decl, initial()))
        with conn.transaction(force_rollback=True):
            conn.execute(decl)
            for action in ["FETCH FIRST", "FETCH 0", "MOVE 2", "FETCH RELATIVE -1", "FETCH ABSOLUTE -2",
                           "MOVE BACKWARD -2", "FETCH LAST", "FETCH BACKWARD 0", "FETCH -2",
                           "MOVE RELATIVE 1", "FETCH BACKWARD ALL", "MOVE ALL", "MOVE BACKWARD ALL",
                           "FETCH ABSOLUTE 0", "FETCH RELATIVE 3", "MOVE BACKWARD 1", "FETCH NEXT"]:
                text = spelling(action + " FROM c")
                state = accept(model(path, text, state))
                conn.execute(text)
                current = conn.execute("FETCH RELATIVE 0 FROM c").fetchall()
                entry, = state["cursors"]
                k = entry.get("rowNumber")
                require(current == ([(k + 1,)] if k else []), (size, text, current, entry))
                steps += 1
    return steps


def observations(conn, path, spelling):
    decl = spelling("DECLARE c NO SCROLL CURSOR FOR SELECT id FROM people ORDER BY id")
    base = accept(model(path, decl, initial(), True))
    move = spelling("MOVE NEXT FROM c")
    unknown = accept(model(path, move, base, True))
    text = spelling("FETCH ABSOLUTE 2 FROM c")
    require(unknown["cursors"][0]["positionLimit"] == 1, unknown)
    accept(model(path, text, unknown, True))
    partial = accept(model(path, spelling("MOVE 3 FROM c"), base, True))
    failure(model(path, text, partial, True), "unsupported", "cursor_scroll_evidence")
    base["cursors"][0]["rowCount"] = 3
    state = accept(model(path, move, base, True))
    check_position(state, 3, 1)
    state = accept(model(path, text, state, True))
    check_position(state, 3, 2)
    require(observe(conn, [decl, move], text) == ("00000", [("id", 23)], (1, 1)), "forward movement")
    require(observe(conn, [decl, move, text], text)[0] == "55000", "same row refetch")
    failure(model(path, text, state, True), "invalid", "cursor_no_scroll")
    del state["cursors"][0]["rowCount"]
    failure(model(path, text, state, True), "invalid", "cursor_no_scroll")
    state["cursors"][0]["rowNumber"] = 1
    accept(model(path, text, state, True))
    for facts in [dict(rowNumber=0), dict(rowCount=0), dict(rowNumber=2, rowCount=1),
                  dict(rowNumber=-1), dict(rowNumber="1"), dict(rowCount=1 << 63),
                  dict(position="after"), dict(position="before"), dict(position="unknown")]:
        bad = dict(state, cursors=[dict(state["cursors"][0], **facts)])
        failure(model(path, text, bad, True), "invalid", "environment.cursorState")
    known = accept(model(path, spelling("DECLARE c CURSOR FOR SELECT 1"), initial()))
    known["cursors"][0]["rowCount"] = 2
    failure(model(path, text, known), "invalid", "environment.cursorState")


def unmeasured(conn, path, spelling):
    """The same bounds work independently of the unknown size of the table."""
    counts = Counter()
    for size in (0, 1, 3):
        source = f"SELECT id FROM people WHERE id <= {size} ORDER BY id"
        decl = spelling("DECLARE c NO SCROLL CURSOR FOR " + source)
        state = accept(model(path, decl, initial(), True))
        setup = [decl]
        for step, bound in [("MOVE NEXT", 1), ("FETCH ABSOLUTE 2", 2), ("MOVE RELATIVE 1", 3),
                            ("FETCH BACKWARD -2", 5), ("FETCH ABSOLUTE 6", 6)]:
            text = spelling(step + " FROM c")
            code, columns, _ = observe(conn, setup, text)
            require(code == "00000", (size, step, code))
            state = accept(model(path, text, state, True))
            require(state["cursors"][0]["positionLimit"] == bound, state)
            require(columns == ([("id", 23)] if step.startswith("FETCH") else []), columns)
            if bound in (2, 6):
                counts[code] += 1
            setup.append(text)
            for retry in ["FETCH FIRST", "MOVE ABSOLUTE 0", "MOVE BACKWARD ALL"]:
                rewind = spelling(retry + " FROM c")
                code, _, _ = observe(conn, setup, rewind)
                require(code == "55000", (size, setup, rewind, code))
                failure(model(path, rewind, state, True), "invalid", "cursor_no_scroll")
                counts[code] += 1
        entry, = state["cursors"]
        for change in [dict(positionLimit=0), dict(positionLimit=1, position="onRow", rowNumber=2),
                       dict(position="before"), dict(position="after", rowCount=6)]:
            bad = dict(state, cursors=[dict(entry, **change)])
            failure(model(path, text, bad, True), "invalid", "environment.cursorState")
    require(counts == {"00000": 6, "55000": 45}, counts)
    return counts


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--local-bin", type=Path, required=True)
    with local_cluster(parser.parse_args().local_bin) as conn, TemporaryDirectory() as tmp:
        require(conn.info.server_version == 160015, conn.info.server_version)
        conn.execute("CREATE TEMP TABLE people AS SELECT generate_series(1,3) AS id")
        path = Path(tmp) / "cursor.json"
        for spelling in (lambda q: q, render):
            counts = matrix(conn, path, spelling)
            require(counts == {"00000": 158, "55000": 126}, counts)
            steps = sequences(conn, path, spelling)
            require(steps == 68, steps)
            observations(conn, path, spelling)
            bounded = unmeasured(conn, path, spelling)
            print("Cursor states", dict(counts), steps, "sequential commands, bounded", dict(bounded))


if __name__ == "__main__":
    main()
