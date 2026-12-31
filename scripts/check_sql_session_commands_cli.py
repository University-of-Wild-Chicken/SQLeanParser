#!/usr/bin/env python3
"""Compare SQL routine validation, invocation and setting lifetimes on PostgreSQL 16."""
import argparse
from dataclasses import dataclass
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from check_initial_creation_cli import direct, typed
from check_postgresql_cli import connection
from check_procedure_call_cli import canonical, native
from check_session_guc_cli import seed


@dataclass(frozen=True)
class Case:
    body: str
    show: tuple = ()
    failure: tuple = ()
    validation: str = ""


def examples():
    for kind in ("void", "procedure", "int"):
        for entry in [
            Case("SHOW work_mem", ("4MB",)),
            Case("SET LOCAL work_mem='1MB'; SHOW work_mem", ("1MB",)),
            Case("SET work_mem='2MB'; SET LOCAL work_mem='8MB'; SHOW work_mem", ("8MB",)),
            Case("SET LOCAL work_mem='1MB'; SET work_mem='16MB'; SHOW work_mem", ("16MB",)),
            Case("SET work_mem='1MB'; SHOW work_mem; RESET work_mem; SHOW work_mem", ("1MB","4MB")),
            Case("SET work_mem='64kB'; SET enable_seqscan=off; SHOW work_mem; SHOW enable_seqscan", ("64kB","off")),
            Case("SET LOCAL client_min_messages='warning'; SHOW client_min_messages", ("warning",)),
            Case("SET search_path='public'; SHOW search_path", ("public",)),
            Case("SET work_mem='63kB'; SHOW unknown.guc", (), (1, "22023")),
            Case("SET work_mem='2MB'; SHOW work_mem; SET work_mem='63kB'", ("2MB",), (3, "22023")),
            Case("SHOW unknown.guc; SET work_mem='63kB'", (), (1, "42704")),
            Case("SHOW work_mem; SHOW unknown.guc", ("4MB",), (2, "42704")),
        ]:
            yield kind, entry
    for body in ("SHOW work_mem","SET work_mem='63kB'; SHOW unknown.guc", "RESET work_mem"):
        yield "scalar", Case(body, validation="42P13")


def program(kind, entry):
    header = "PROCEDURE f()" if kind == "procedure" else "FUNCTION f() RETURNS " + (
        "void" if kind == "void" else "int")
    body = entry.body + ("; SELECT 7" if kind == "int" else "")
    return "CREATE " + header + " LANGUAGE sql AS $$" + body + "$$"


NAMES = ("work_mem", "client_min_messages", "enable_seqscan", "search_path")


def receipts(pg, sql, kind, case):
    setup = "BEGIN;" + sql + ";"
    call = "CALL f();" if kind == "procedure" else "SELECT f();"
    native(pg, setup + "ROLLBACK", case.validation or None)
    if case.validation:
        return
    if case.failure:
        native(pg, setup + call + "ROLLBACK", case.failure[1])
        return
    sample = "SELECT json_build_array(" + ",".join(f"current_setting('{n}')" for n in NAMES) + ");"
    values = {}
    for op in ("ROLLBACK", "COMMIT"):
        cleanup = "DROP " + ("PROCEDURE" if kind == "procedure" else "FUNCTION") + " f();" if op == "COMMIT" else ""
        out = native(pg, sample + setup + call + sample + op + ";" + sample + cleanup).splitlines()
        if kind == "int":
            assert out[1] == "7", (sql, out)
        values[op] = tuple(map(json.loads, (out[0], out[-2], out[-1])))
    before, now, commit = values["COMMIT"]
    assert values["ROLLBACK"] == (before, now, before), (sql, values)
    return {name: dict(current=a, onCommit=b, onRollback=c)
            for name,a,b,c in zip(NAMES, now, commit, before, strict=True)}


def compare(sql, case, params, observation, *, registered=False):
    default = direct(sql, params)
    report = typed(sql, params)["static"]
    if registered:
        body = report.pop("bodyAssurance")
        assert report["status"] == "valid" and default == dict(body, creationAssurance=report), (sql, default)
    else:
        assert report == default, (sql, default)
    code = case.validation or (case.failure and case.failure[1])
    for checked, doc in [(False, default), (True, direct(sql, params, "checked"))]:
        status = ("rejected" if checked else "invalid") if code else ("checked" if checked else "valid")
        assert doc["status"] == status and doc["stage"] == "sql-body", (sql, params, doc)
        if code:
            assert doc["diagnostic"]["code"] == "postgresql." + code and "changedSettings" not in doc, doc
        if case.validation:
            assert doc["failurePhase"] == "validation" and "sessionCommands" not in doc, doc
            continue
        if case.failure:
            assert doc["failedStatement"] == case.failure[0], doc
        else:
            actual = doc["changedSettings"]
            for k, fact in observation.items():
                if k in actual:
                    assert actual[k] == fact, (sql, k, fact, doc)
                else:
                    assert len(set(fact.values())) == 1, (sql, k, fact, doc)
        commands = doc["sessionCommands"]
        tags = [c.split()[0] for c in case.body.split(";")]
        if case.failure:
            tags = tags[:case.failure[0]-1]
        assert [o["command"] for o in commands] == tags, (sql, doc)
        assert tuple(row[0] for o in commands for row in o["rows"]) == case.show, (sql, doc)


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--local-bin", required=True)
    with connection(ap.parse_args()) as pg, TemporaryDirectory() as folder:
        assert native(pg, "SHOW server_version_num") == "160015"
        supplied = Path(folder)/"session.json"
        opened = Path(folder)/"empty.json"
        opened.write_text('{"tables":[]}')
        for entry in examples():
            kind, case = entry
            sql = program(kind, case)
            for source in (sql, canonical(sql)):
                observation = receipts(pg, source, kind, case)
                compare(source, case, [], observation)
        state = seed(pg) | {"phase":"active","snapshotTaken":True}
        supplied.write_text(json.dumps({"tables":[], "sessionSettings":state}))
        for kind, case in examples():
            sql = program(kind, case)
            for source in (sql, canonical(sql)):
                observation = receipts(pg, source, kind, case)
                compare(source, case, ["--schema", str(supplied)], observation)
                prior = direct(source, ["--schema", str(opened)])
                if case.failure and case.failure[1] == "42704":
                    # The compact catalog assumes stock settings for this
                    # failure. Check the command prefix and first error too.
                    assert prior["externalConditions"] and "settingPlan" not in prior, prior
                    compare(source, case, ["--schema", str(opened)], observation, registered=True)
                    continue
                assert "sessionCommands" not in prior and "changedSettings" not in prior, prior
                # An isolated stock SHOW has a known descriptor even when
                # the session value and its lifetime are unspecified.
                if case.body == "SHOW work_mem" and kind != "int":
                    assert prior["profile"] == "sqlean-pg16-utility-options-v0.1"
                    assert prior["stage"] == "sql-body" and prior["utilityStatement"] == 1
                    assert prior["externalConditions"]
                    if case.validation:
                        assert prior["status"] == "invalid" and prior["failurePhase"] == "validation"
                        assert prior["diagnostic"]["code"] == "postgresql." + case.validation
                    else:
                        assert prior["status"] == "valid" and prior["outputColumns"] == []
                elif case.validation:
                    assert prior["status"] == "invalid" and prior["failurePhase"] == "validation"
                    assert prior["diagnostic"]["code"] == "postgresql." + case.validation
                    assert "settingPlan" not in prior
                else:
                    assert prior["stage"] == "sql-body" and prior["externalConditions"]
                    assert prior["status"] == ("invalid" if case.failure else "valid"), prior
                    commands = case.body.split(";")
                    if case.failure:
                        assert prior["failedStatement"] == case.failure[0] and prior["failurePhase"] == "execution"
                        assert prior["diagnostic"]["code"] == "postgresql." + case.failure[1]
                        commands = commands[:case.failure[0]]
                    assert [x["command"] for x in prior["settingPlan"]] == [c.split()[0] for c in commands], prior
        for extra in ({"phase":"idle","snapshotTaken":False}, {"snapshotTaken":False}, {"closedNames":[]}):
            supplied.write_text(json.dumps({"tables":[], "sessionSettings":state | extra}))
            sql = program("procedure", Case("SET work_mem='1MB'; SHOW unknown.guc"))
            report = direct(sql, ["--schema", str(supplied)])
            assert report["status"] == "unsupported" and "sessionCommands" not in report, report
    print(f"Verified {len(list(examples()))} SQL session programs, source and rendering, fresh and supplied settings")


if __name__ == "__main__":
    main()
