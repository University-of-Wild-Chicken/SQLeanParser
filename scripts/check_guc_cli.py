#!/usr/bin/env python3
"""Run PostgreSQL 16 Boolean GUC transitions on a real unprivileged autocommit connection."""
import argparse
from copy import deepcopy
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from check_assurance_cli import EXIT_CODES, invoke
from check_postgresql_cli import connection, run
from check_postgresql_grammar_cli import require, strict_json

PROFILE = "sqlean-pg16-guc-v0.1"
NAMES = ("enable_seqscan", "enable_indexscan", "enable_hashjoin")
FACTORY = dict.fromkeys(NAMES, True)
WARNING = "SET LOCAL can only be used in transaction blocks"
SORTED_NAMES = sorted(NAMES)
READ_STATE = (
    "SELECT name, setting, reset_val FROM pg_settings WHERE name IN ("
    + ", ".join("'" + name + "'" for name in SORTED_NAMES)
    + ") ORDER BY name;"
)

# Input SQL, expected observed SHOW column or write target, resulting Boolean if writing, native SQLSTATE.
CASES = [
    ('SHOW "ENABLE_SEQSCAN"', NAMES[0], None, "00000"),
    ("SET SESSION enable_indexscan TO 'FaL'", NAMES[1], False, "00000"),
    ("SHOW enable_indexscan", NAMES[1], None, "00000"),
    ("SET enable_hashjoin = 01", NAMES[2], True, "00000"),
    ('SET "ENABLE_SEQSCAN" TO TRUE', NAMES[0], True, "00000"),
    ("SET LOCAL enable_seqscan TO off", NAMES[0], False, "00000"),
    ("SET enable_seqscan TO DEFAULT", NAMES[0], None, "00000"),
    ("SET enable_hashjoin TO 'o'", NAMES[2], None, "22023"),
    ("SET LOCAL enable_hashjoin TO '00'", NAMES[2], None, "22023"),
    ("SET enable_hashjoin TO ' yes '", NAMES[2], None, "22023"),
    ("SET enable_hashjoin TO '9ms'", NAMES[2], None, "22023"),
    ("SET enable_indexscan TO 'of'", NAMES[1], False, "00000"),
    ("RESET enable_hashjoin", NAMES[2], None, "00000"),
    ("RESET enable_indexscan", NAMES[1], None, "00000"),
    ("SHOW enable_hashjoin", NAMES[2], None, "00000"),
]
for literal in [
    "0",
    "off",
    "f",
    "fa",
    "fal",
    "fals",
    "false",
    "n",
    "no",
    "of",
    "1",
    "on",
    "t",
    "tr",
    "tru",
    "true",
    "y",
    "ye",
    "yes",
]:
    CASES.append(
        (
            "SET enable_indexscan = '" + literal + "'",
            NAMES[1],
            literal in {"1", "on", "t", "tr", "tru", "true", "y", "ye", "yes"},
            "00000",
        )
    )


def spelling(flag):
    return "on" if flag else "off"


def report(sql, path=None, status="valid", extra=(), profile=PROFILE):
    args = ["--assurance", "contract", *extra]
    if path is not None:
        args += ["--guc-state", str(path)]
    result = invoke(args, stdin=sql)
    require(result.returncode == EXIT_CODES[status] and not result.stderr, (sql, result))
    payload = strict_json(result.stdout)
    require((payload["status"], payload["profile"]) == (status, profile), (sql, payload))
    if status != "valid":
        require(
            payload["evidence"] == "none"
            and "outputGucState" not in payload
            and "outputColumns" not in payload,
            (sql, payload),
        )
    return payload


def transition(path, snapshot, case):
    sql, key, value, sqlstate = case
    path.write_text(json.dumps(snapshot))
    payload = report(sql, path, "valid" if sqlstate == "00000" else "invalid")
    rendered = invoke(["--postgres"], stdin=sql)
    require(rendered.returncode == 0 and rendered.stdout, (sql, rendered))
    canonical = rendered.stdout.strip().removesuffix(";")
    require(report(canonical, path, payload["status"]) == payload, (sql, canonical))
    after = deepcopy(snapshot)
    tag = sql.split()[0]
    is_local = sql.startswith("SET LOCAL")
    if sqlstate != "00000":
        require(payload["diagnostic"]["code"] == "postgresql." + sqlstate, (sql, payload))
    else:
        if tag != "SHOW" and not is_local:
            after["current"][key] = snapshot["reset"][key] if value is None else value
        descriptors = [{"name": key, "type": "text", "nullable": False}] if tag == "SHOW" else []
        rows = [[spelling(after["current"][key])]] if tag == "SHOW" else []
        require(
            payload["outputGucState"] == after
            and payload["resultRows"] == rows
            and payload["commandTag"] == tag
            and payload["outputColumns"] == descriptors
            and payload["outputCollations"] == (["default"] if descriptors else [])
            and payload["typePrecision"] == "exact"
            and payload["evidence"] == "declarative-derivation"
            and payload["catalogUnchanged"] is True
            and payload["warnings"] == ([WARNING] if is_local else []),
            (sql, payload, after),
        )
    return canonical, after


def native(psql, cases, *, canonical):
    # The role has actual per-session reset values differing from factory defaults.
    cmds = ["SET enable_seqscan TO on;"]
    expected = []
    warnings = 0
    for case, rendered, after in cases:
        sql, key, _, state = case
        form = rendered if canonical else sql
        cmds.extend([form + ";", "\\echo :SQLSTATE"])
        if sql.startswith("SHOW") and state == "00000":
            expected.append(spelling(after["current"][key]))
        if sql.startswith("SET LOCAL"):
            warnings += 1
        expected.append(state)
        if sql.startswith("SHOW"):
            cmds += [form, "\\gdesc"]
            expected.append(key + "|text")
        cmds.append(READ_STATE)
        expected.extend(
            name + "|" + spelling(after["current"][name]) + "|" + spelling(after["reset"][name])
            for name in SORTED_NAMES
        )
    actual = run([*psql, "-XqAt"], input="\n".join(cmds))
    require(
        actual.stdout.splitlines() == expected,
        (canonical, list(zip(actual.stdout.splitlines(), expected))[-12:]),
    )
    require(actual.stderr.count(WARNING) == warnings, actual.stderr)


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--local-bin", required=True)
    args = ap.parse_args()
    with TemporaryDirectory() as tmp, connection(args) as psql:
        version = run([*psql, "-XqAtc", "SHOW server_version_num"]).stdout.strip()
        require(160000 <= int(version) < 170000, version)
        stats = run(
            [
                *psql,
                "-XqAtc",
                READ_STATE.replace(
                    "name, setting, reset_val", "name,context,vartype,boot_val,setting,reset_val"
                ),
            ]
        )
        require(stats.stdout.splitlines() == [key + "|user|bool|on|on|on" for key in SORTED_NAMES], stats)
        run(
            [*psql, "-XqAt", "-v", "ON_ERROR_STOP=1"],
            input="CREATE ROLE guc_reader LOGIN;\n"
            "ALTER ROLE guc_reader SET enable_seqscan TO off;\nALTER ROLE guc_reader SET enable_hashjoin TO off;",
        )
        as_role = psql.copy()
        as_role[as_role.index("-U") + 1] = "guc_reader"
        reset = {NAMES[0]: False, NAMES[1]: True, NAMES[2]: False}
        current = dict(reset, enable_seqscan=True)
        snapshot = {"autocommit": True, "current": current, "reset": reset}
        path = Path(tmp) / "guc-state.json"
        results = []
        for case in CASES:
            canonical, snapshot = transition(path, snapshot, case)
            results.append((case, canonical, snapshot))
        for canonical in [False, True]:
            native(as_role, results, canonical=canonical)
        default = report("SHOW enable_seqscan")
        require(
            default["outputGucState"] == {"autocommit": True, "current": FACTORY, "reset": FACTORY}
            and default["resultRows"] == [["on"]],
            default,
        )
        # A supplied Boolean registry remains authoritative. Without one,
        # richer settings use the fresh-cluster projection.
        for cmd, n, display in [("SET work_mem TO '1MB'", "work_mem", "1MB"),
                                ("SHOW search_path", "search_path", '"$user", public')]:
            report(cmd, path, status="unsupported")
            reply = report(cmd, profile="sqlean-pg16-session-settings-v0.1")
            state = reply["outputSessionSettings"]
            setting, = [e for e in state["entries"] if e["name"] == n]
            show = cmd.startswith("SHOW")
            image = {"display": display, "overridden": not show}
            require(state["authenticated"] == "sqlean_test" and state["phase"] == "idle"
                    and reply["evidence"] == "declarative-derivation" and not reply["warnings"]
                    and reply["commandTag"] == cmd.split()[0] and reply["resultRows"] == ([[display]] if show else [])
                    and reply["outputColumns"] == ([{"name": n, "type": "text", "nullable": False}] if show else [])
                    and setting["current"] == setting["onCommit"] == setting["onRollback"] == image
                    and setting["reset"] == {"display": display if show else "4MB", "overridden": False}, cmd)
            actual = run([*psql, "-XqAt", "-v", "ON_ERROR_STOP=1"],
                         input=f"LOAD 'plpgsql';\n{cmd};\nSELECT current_setting('{n}');")
            require(actual.stdout.splitlines() == ([display, display] if show else [display]), cmd)
        for cmd in ["RESET ALL", "SHOW ALL"]:
            report(cmd, path, status="unsupported")
            initial = report(cmd, profile="sqlean-pg16-initial-catalog-v0.1")
            columns = [{"name": name, "type": "text", "nullable": name != "name"}
                       for name in ("name", "setting", "description")] if cmd == "SHOW ALL" else []
            require(initial["outputColumns"] == columns and initial["commandTag"] == cmd.split()[0]
                    and initial["catalogUnchanged"] and initial["externalConditions"]
                    and "resultRows" not in initial, (cmd, initial))
            actual = run([*as_role, "-XqAt", "-v", "ON_ERROR_STOP=1"], input=cmd + ";\n\\echo :SQLSTATE")
            require(actual.stdout.splitlines()[-1] == "00000", cmd)
        report("SHOW enable_seqscan", status="inconclusive", extra=["--max-depth", "0"])
        report("SHOW enable_seqscan", status="unsupported", extra=["--param-types", "int"])
        path.write_text(json.dumps(dict(snapshot, autocommit=False)))
        report("SET LOCAL enable_seqscan TO on", path, "unsupported")
        tx = run(
            [*as_role, "-XqAt", "-v", "ON_ERROR_STOP=1"],
            input="BEGIN;\nSET LOCAL enable_seqscan TO on;\nSHOW enable_seqscan;\nROLLBACK;\nSHOW enable_seqscan;",
        )
        require(tx.stdout.splitlines() == ["on", "off"] and not tx.stderr, tx)
        path.write_text('{"autocommit": true, "current": {}, "reset": {}}')
        report("SHOW enable_seqscan", path, "invalid")
        path.write_text(json.dumps(dict(snapshot, unknown=True)))
        report("SHOW enable_seqscan", path, "invalid")
        misuse = invoke(["--guc-state", str(path), "--assurance", "contract"], stdin="SELECT 1")
        require(misuse.returncode == 2, misuse)
    print(
        f"PASS: {len(results)} Boolean GUC transitions, {2*len(results)} native SQLSTATEs and "
        f"three effective current/reset comparisons per SQL form on PostgreSQL {version}"
    )


if __name__ == "__main__":
    main()
