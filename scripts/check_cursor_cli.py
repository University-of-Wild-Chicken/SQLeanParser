#!/usr/bin/env python3
"""Compare SQL cursor descriptors, movement, lifetimes and failures with PostgreSQL 16."""
import argparse
import copy
import json
from pathlib import Path
import tempfile

from check_assurance_cli import EXIT_CODES, invoke
from check_postgresql_cli import ROOT, connection
from check_procedure_call_cli import canonical, native

PROFILE = "sqlean-pg16-cursor-v0.1"
TABLES = [{"name": "people", "columns": [{"name": "id", "type": "int"}]}]


def initial(transaction="active", read_only=False):
    return {"transaction": transaction, "readOnly": read_only, "cursors": []}


def report(path, state, sql, status="valid", params=None, tier="contract", code=None, profile=PROFILE):
    doc = {"tables": TABLES}
    if state is not None:
        doc["cursorState"] = state
    path.write_text(json.dumps(doc))
    options = ["--assurance", tier, "--schema", str(path)]
    if params:
        options += ["--param-types", params]
    run = invoke(options, stdin=sql)
    answer = json.loads(run.stdout)
    assert (run.returncode, answer["profile"], answer["status"]) == (EXIT_CODES[status], profile, status), (sql, answer)
    if code is not None:
        assert answer["diagnostic"]["code"] == code, (sql, answer)
    return answer


def script(statements):
    return ";\n".join(statements) + ";"


def pinned_sources():
    rows = (ROOT / "fixtures/statement_families/concrete.jsonl").read_text().splitlines()
    observed = {"DeclareCursorStmt": 0, "ClosePortalStmt": 0, "FetchStmt": 0}
    for line in rows:
        row = json.loads(line)
        family = row["grammar_family"]
        if family not in observed:
            continue
        sql = row["sql"]
        assert row["raw_sql"] == sql
        assert invoke(["--assurance", "syntax"], stdin=sql).returncode == 0, sql
        assert invoke(["--assurance", "syntax"], stdin=canonical(sql)).returncode == 0
        observed[family] += 1
    assert observed == {"DeclareCursorStmt": 50, "ClosePortalStmt": 31, "FetchStmt": 50}, observed


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--local-bin", required=True)
    args = parser.parse_args()
    with connection(args) as psql, tempfile.TemporaryDirectory() as directory:
        path = Path(directory) / "cursors.json"
        assert int(native(psql, "SHOW server_version_num")) // 10000 == 16
        native(psql, "CREATE TABLE people (id integer NOT NULL); INSERT INTO people VALUES (1),(2),(3)")
        inventory = "SELECT name,is_holdable,is_scrollable,is_binary FROM pg_cursors ORDER BY name"
        declaration = 'DECLARE "Next" SCROLL CURSOR WITHOUT HOLD FOR SELECT id, \'hi\'::text AS label FROM people ORDER BY id'
        commands = [declaration, 'FETCH IN "Next"', 'MOVE 0x1 FROM "Next"', 'FETCH RELATIVE -1 IN "Next"',
                    'FETCH BACKWARD 0 "Next"', 'FETCH ABSOLUTE +3 "Next"', 'MOVE BACKWARD ALL "Next"',
                    'FETCH ALL IN "Next"', 'FETCH FIRST "Next"', 'FETCH LAST "Next"', 'CLOSE "Next"']
        outputs = ["Next|f|t|f", "id|integer", "label|text", "1|hi", "1|hi", "1|hi", "3|hi",
                   "1|hi", "2|hi", "3|hi", "1|hi", "3|hi"]
        for render in (lambda sql: sql, canonical):
            sequence = [render(sql) for sql in commands]
            describe = render('FETCH NEXT FROM "Next"') + "\n\\gdesc\n"
            actual = native(psql, script(["BEGIN", sequence[0], inventory]) + "\n" + describe +
                            script([*sequence[1:], inventory, "ROLLBACK"]))
            assert actual.splitlines() == outputs, (sequence, actual)
            for tier, expected in (("contract", "valid"), ("checked", "checked")):
                state = initial()
                for i, sql in enumerate(sequence):
                    cert = report(path, state, sql, expected, tier=tier)
                    if commands[i].startswith("FETCH"):
                        assert [(c["name"], c["type"]) for c in cert["outputColumns"]] == [("id","int32"), ("label","text")]
                        assert cert["outputColumns"] == state["cursors"][0]["outputColumns"]
                        assert cert["outputCollations"] == state["cursors"][0]["outputCollations"]
                    else:
                        assert cert["outputColumns"] == []
                    state = cert["outputCursorState"]
                    if i == 0:
                        assert state["cursors"][0]["scrollable"] is True
                assert state == initial()
        for sql in ["DECLARE U&\"cu\\0072\" BINARY INSENSITIVE CURSOR WITH HOLD FOR SELECT 1",
                    "DECLARE cur ASENSITIVE NO SCROLL CURSOR WITH HOLD FOR SELECT 1",
                    "DECLARE cur SCROLL SCROLL CURSOR WITH HOLD FOR SELECT 1 FOR UPDATE"]:
            for spelling in (sql, canonical(sql)):
                state = report(path, initial("idle"), spelling)["outputCursorState"]
                assert state["cursors"][0]["committed"]
                # pg_cursors determines default scrollability when the declaration omitted it.
                flags = native(psql, script([spelling, inventory, "BEGIN", "DECLARE tx CURSOR FOR SELECT 1",
                                            "DECLARE held CURSOR WITH HOLD FOR SELECT 1", "ROLLBACK", inventory, "CLOSE ALL", inventory]))
                expected = "cur|t|{}|{}".format("f" if ("NO SCROLL" in sql or "BINARY" in sql) else "t", "t" if "BINARY" in sql else "f")
                assert flags.splitlines() == [expected, expected], (spelling, flags)
                assert not report(path, state, "CLOSE ALL")["outputCursorState"]["cursors"]
        # Explicit tx-end materialization and prior committed portal survive unrelated rollback.
        assert native(psql, script(["BEGIN", "DECLARE kept NO SCROLL CURSOR WITH HOLD FOR SELECT 1",
                           "DECLARE lost CURSOR FOR SELECT 2", "COMMIT", inventory, "BEGIN",
                           "DECLARE rolled CURSOR WITH HOLD FOR SELECT 3", "ROLLBACK", inventory, "FETCH ALL kept"])) == (
                               "kept|t|f|f\nkept|t|f|f\n1")
        bound = "DECLARE p NO SCROLL CURSOR FOR SELECT $1::int AS bound"
        for sql in (bound, canonical(bound)):
            state = report(path, initial(), sql, params="int")["outputCursorState"]
            assert state["cursors"][0]["parameterTypes"] == "int"
            fetched = report(path, state, "FETCH ALL IN p")
            assert fetched["outputColumns"][0]["name"] == "bound"
            assert native(psql, "BEGIN;\n" + sql + "\n\\bind 7\n\\g\nFETCH ALL p; ROLLBACK;") == "7"
        forward = "DECLARE f NO SCROLL CURSOR FOR SELECT id FROM people ORDER BY id"
        state = report(path, initial(), forward)["outputCursorState"]
        zeros = ["MOVE BACKWARD ALL f", "FETCH ABSOLUTE 0 f", "FETCH RELATIVE 0 f", "FETCH FIRST f",
                 "MOVE BACKWARD 0 f", "FETCH BACKWARD -1 f", "MOVE FORWARD ALL f", "FETCH 0 f"]
        for render in (lambda sql: sql, canonical):
            temp = state
            for sql in zeros:
                temp = report(path, temp, render(sql))["outputCursorState"]
            assert native(psql, script(["BEGIN", render(forward), *(render(sql) for sql in zeros), "ROLLBACK"])) == "1\n2"
        one = report(path, state, "FETCH FIRST f")["outputCursorState"]
        report(path, one, "FETCH 0 f", "unsupported", code="cursor_scroll_evidence")
        on_row = copy.deepcopy(one)
        on_row["cursors"][0]["position"] = "onRow"
        no_scroll = [("FETCH PRIOR f", state), ("FETCH BACKWARD 0 f", state), ("FETCH LAST f", state), ("FETCH 0 f", on_row)]
        for sql, snapshot in no_scroll:
            report(path, snapshot, sql, "invalid", code="cursor_no_scroll")
            native(psql, script(["BEGIN", forward, *(["FETCH FIRST f"] if snapshot is on_row else []), sql]), "55000")
        for sql, begin, state_name, code in [
            ("DECLARE q CURSOR FOR SELECT 1 INTO t", "BEGIN;", "42601", "postgresql.42601"),
            ("DECLARE q CURSOR FOR SELECT absent INTO t", "BEGIN;", "42601", "postgresql.42601"),
            ("DECLARE q SCROLL NO SCROLL CURSOR FOR SELECT 1 INTO t", "BEGIN;", "42P11", "postgresql.42P11"),
            ("DECLARE q CURSOR FOR SELECT 1", "", "25P01", "cursor_transaction"),
            ("FETCH missing", "BEGIN;", "34000", "cursor_missing"),
            ("CLOSE missing", "BEGIN;", "34000", "cursor_missing"),
            ("DECLARE q SCROLL NO SCROLL CURSOR FOR SELECT 1", "BEGIN;", "42P11", "cursor_options"),
            ("DECLARE q INSENSITIVE ASENSITIVE CURSOR FOR SELECT 1", "BEGIN;", "42P11", "cursor_options"),
            ("DECLARE q SCROLL CURSOR FOR SELECT id FROM people FOR UPDATE", "BEGIN;", "0A000", "cursor_options"),
            ("DECLARE q CURSOR WITH HOLD FOR SELECT id FROM people FOR UPDATE", "BEGIN;", "0A000", "cursor_options"),
            ("DECLARE q INSENSITIVE CURSOR FOR SELECT id FROM people FOR SHARE", "BEGIN;", "42P11", "cursor_options"),
            ("DECLARE q CURSOR FOR SELECT id FROM people FOR UPDATE", "BEGIN READ ONLY;", "25006", "cursor_read_only"),
        ]:
            report(path, initial("active" if begin else "idle", "READ ONLY" in begin), sql, "invalid", code=code)
            native(psql, begin + sql, state_name)
        report(path, state, forward, "invalid", code="cursor_duplicate")
        native(psql, script(["BEGIN", forward, forward]), "42P03")
        report(path, initial("failed"), "CLOSE ALL", "invalid", code="cursor_failed_transaction")
        # Keep psql alive across the first error; check the subsequent command's 25P02.
        native(psql, "BEGIN;\n\\set ON_ERROR_STOP off\nSELECT 1/0;\n\\set ON_ERROR_STOP on\nCLOSE ALL;", "25P02")
        nested = "DECLARE q CURSOR FOR SELECT 1 WHERE EXISTS (SELECT id FROM people FOR UPDATE)"
        report(path, initial(read_only=True), nested, "unsupported", code="cursor_read_only_shape")
        native(psql, "BEGIN READ ONLY;" + nested, "25006")
        ordinary = "DECLARE ordinary CURSOR FOR SELECT id FROM people"
        implicit = report(path, initial(), ordinary)["outputCursorState"]
        report(path, implicit, "FETCH PRIOR ordinary", "unsupported", code="cursor_scroll_evidence")
        assert native(psql, script(["BEGIN", ordinary, inventory, "FETCH PRIOR ordinary", "ROLLBACK"])) == "ordinary|f|t|f"
        implicit["cursors"][0]["scrollable"] = True
        report(path, implicit, "FETCH PRIOR ordinary")
        damaged = copy.deepcopy(implicit)
        damaged["cursors"][0]["outputColumns"][0]["type"] = "text"
        report(path, damaged, "CLOSE ALL", "invalid", code="environment.cursorState")
        universal = report(path, None, "CLOSE ALL")
        assert "outputCursorState" not in universal and universal["staticContract"]["command"] == "close-all"
        effect = report(path, None, "CLOSE ordinary", profile="sqlean-pg16-named-cursor-v0.1")
        assert effect["cursorEffect"]["name"] == "ordinary" and effect["cursorEffect"]["whenBound"] == "remove"
        assert "outputCursorState" not in effect
        report(path, initial(), "CLOSE ordinary", "invalid", code="cursor_missing")
    pinned_sources()
    print("Passed PostgreSQL 16 original/canonical cursor sequences, native descriptors, state transitions, holdability, "
          "bind parameters and 19 SQLSTATE controls. All 131 pinned DECLARE/FETCH/CLOSE sources "
          "round-trip through the typed parser.")


if __name__ == "__main__":
    main()
