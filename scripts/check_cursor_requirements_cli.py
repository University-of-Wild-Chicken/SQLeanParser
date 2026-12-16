#!/usr/bin/env python3
"""Exercise PG16 cursor requirements and the corresponding supplied transitions."""
import argparse
from collections import Counter
import hashlib
import json
from pathlib import Path
from tempfile import TemporaryDirectory

import psycopg

from check_assurance_cli import EXE, EXIT_CODES, invoke
from check_initial_scalar_calls_cli import typed
from check_postgresql_cli import connection
from check_postgresql_production_pairs_cli import probes
from check_typed_production_incidence_cli import EMPTY

SOURCE = "d9534a100e08939d11d8042ceb021dafa135fa2546971975cb1217c6764aa3be"
STATES = {"cursor_missing": "34000", "cursor_duplicate": "42P03", "cursor_no_scroll": "55000",
          "cursor_options": "42P11", "cursor_transaction": "25P01"}


def samples():
    grammar = probes()
    ids = [50, 88, 106, 268, 370, *range(3125, 3181), *range(5296, 5329)]
    rows = [(str(i), grammar[i]["sql"]) for i in ids]
    assert hashlib.sha256(json.dumps(rows).encode()).hexdigest() == SOURCE
    return [q for _, q in rows]


def declaration(scroll):
    return f"DECLARE witness_1 {scroll} CURSOR FOR SELECT i FROM (VALUES (1),(2)) t(i)"


def native(conn, sql, scroll, position):
    with conn.transaction(force_rollback=True):
        if scroll:
            conn.execute(declaration(scroll))
            if position == "onRow":
                conn.execute("FETCH NEXT FROM witness_1")
            elif position == "after":
                conn.execute("MOVE ALL FROM witness_1")
        try:
            cmd = conn.execute(sql)
        except psycopg.Error as exc:
            return exc.sqlstate, [], []
        descriptor = [(c.name, c.type_code) for c in (cmd.description or [])]
        names = conn.execute("SELECT name FROM pg_cursors WHERE name='witness_1'").fetchall()
        return "00000", descriptor, [n for n, in names]


def scenarios(sql):
    yield "", "before"
    yield "SCROLL", "before"
    if sql.upper().lstrip().startswith(("FETCH", "MOVE")):
        for pos in ("before", "onRow", "after"):
            yield "NO SCROLL", pos


def conditional(contract, scroll, position):
    assert contract["kind"] == "cursor-transition" and contract["requiresLiveSession"]
    op = contract["command"]
    if "excluded" in contract:
        assert op == "declare"
        return contract["excluded"].split(".")[1]
    if op == "declare":
        assert contract["unusedName"] == "witness_1" and contract["readOnlyAdmitted"]
        assert contract["portalColumns"] == contract["portalCollations"] == []
        return "42P03" if scroll else "00000"
    if op == "close-all":
        return "00000"
    assert contract["requiresPortal"] == "witness_1"
    if not scroll:
        return "34000"
    if op == "close":
        return "00000"
    assert op in ("fetch", "move") and contract["returnsPortalColumns"] == (op == "fetch")
    assert set(contract["scan"]) == {"before", "onRow", "after", "unknown"}
    need = contract["scan"][position]
    if scroll == "NO SCROLL" and need != "forward":
        if need == "position-dependent":
            return None
        assert need == "scrollable"
        return "55000"
    return "00000"


def supplied(path, sql, state):
    path.write_text(json.dumps({"tables": [], "cursorState": state}))
    run = invoke(["--assurance", "contract", "--schema", str(path)], stdin=sql)
    model = json.loads(run.stdout)
    assert run.returncode == EXIT_CODES[model["status"]]
    assert "staticContract" not in model
    return model


def snapshot(path, scroll, position):
    state = dict(cursors=[], readOnly=False, transaction="active")
    if scroll:
        stored = supplied(path, declaration(scroll), state)
        state = stored["outputCursorState"]
        state["cursors"][0]["position"] = position
    return state


def verify(conn, path, sql, original, counts):
    path.write_text(json.dumps(EMPTY))
    row, = typed(EXE, [sql], path)
    model = row["static"]
    if original is not None:
        assert model == original["static"] and row["canonical"] == original["canonical"]
    contract = model["staticContract"]
    checked = invoke(["--assurance", "checked", "--schema", str(path)], stdin=sql)
    result = json.loads(checked.stdout)
    assert result["staticContract"] == contract
    if "excluded" in contract:
        assert model["status"] == "invalid" and result["status"] == "rejected"
        assert model["diagnostic"]["code"] == result["diagnostic"]["code"] == contract["excluded"]
    else:
        assert model["status"] == result["status"] == "unsupported"
        assert model["diagnostic"]["code"] == result["diagnostic"]["code"] == "cursor_environment"
    assert checked.returncode == EXIT_CODES[result["status"]]
    if contract["command"] == "declare" and "excluded" not in contract:
        assert contract["needsActiveTransaction"] == ("WITH HOLD" not in sql.upper())
    for scroll, position in scenarios(sql):
        observed, columns, names = native(conn, sql, scroll, position)
        expected = conditional(contract, scroll, position)
        assert expected == observed, (sql, scroll, position, contract, observed)
        counts[observed] += 1
        value = supplied(path, sql, snapshot(path, scroll, position))
        if observed == "00000":
            assert value["status"] == "valid", (sql, value)
            assert columns == ([("i", 23)] if contract["command"] == "fetch" else [])
            assert [(c["name"], c["type"]) for c in value["outputColumns"]] == [
                (name, "int32") for name, _ in columns]
            entries = value["outputCursorState"]["cursors"]
            assert len(entries) == len(names)
            if entries:
                assert names == ["witness_1"]
                assert entries[0]["sql"].strip().rstrip(";") == (
                    declaration(scroll) if scroll else sql.strip().rstrip(";"))
        else:
            assert value["status"] == "invalid" and STATES[value["diagnostic"]["code"]] == observed, (sql, value)
    return row


def boundary(conn, path):
    for size in (0, 1, 2, 7):
        for operation in ("FETCH", "MOVE"):
            for first in (True, False):
                sql = f"{operation} ABSOLUTE {1 if first else 2} FROM witness_1"
                with conn.transaction(force_rollback=True):
                    conn.execute("DECLARE witness_1 NO SCROLL CURSOR FOR SELECT * FROM generate_series(1, %s)", (size,))
                    conn.execute("MOVE ALL FROM witness_1")
                    try:
                        conn.execute(sql)
                        observed = "00000"
                    except psycopg.Error as exc:
                        observed = exc.sqlstate
                assert observed == ("55000" if first or size else "00000")
                report = supplied(path, sql, snapshot(path, "NO SCROLL", "after"))
                code = "cursor_no_scroll" if first else "cursor_scroll_evidence"
                assert report["diagnostic"]["code"] == code
    bad = dict(cursors=[], readOnly=False, transaction="failed")
    assert supplied(path, "CLOSE ALL", bad)["diagnostic"]["code"] == "cursor_failed_transaction"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--local-bin", type=Path, required=True)
    counts = Counter()
    with connection(parser.parse_args()) as pg, TemporaryDirectory() as tmp, psycopg.connect(
            host=pg[pg.index("-h")+1], user=pg[pg.index("-U")+1], dbname="postgres",
            autocommit=True, prepare_threshold=None) as conn:
        assert conn.info.server_version == 160015
        path = Path(tmp) / "portals.json"
        for sql in samples():
            row = verify(conn, path, sql, None, counts)
            verify(conn, path, row["canonical"], row, counts)
        boundary(conn, path)
    assert counts == {"00000": 384, "55000": 146, "34000": 118, "42P03": 60, "42P11": 16}, counts
    print("PostgreSQL 16.15 cursor conditions and supplied sessions", dict(counts), "plus 16 boundary controls")


if __name__ == "__main__":
    main()
