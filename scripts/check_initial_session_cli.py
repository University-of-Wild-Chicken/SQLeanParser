#!/usr/bin/env python3
"""Check idle PostgreSQL 16.15 portals, constraints, locks and 2PC lookup."""
import argparse
import hashlib
import json
from pathlib import Path
import re
import subprocess
import tempfile

from check_assurance_cli import EXE, EXIT_CODES
from check_postgresql_cli import connection
from check_postgresql_grammar_cli import require
from check_procedure_call_cli import native


CURSOR = "sqlean-pg16-cursor-v0.1"
CONTROL = "sqlean-pg16-transaction-control-v0.1"
TWO_PHASE = "sqlean-pg16-two-phase-transaction-v0.1"
PROFILES = {
    "DeclareCursorStmt": CURSOR, "ClosePortalStmt": CURSOR, "FetchStmt": CURSOR,
    "LockStmt": CONTROL, "ConstraintsSetStmt": CONTROL, "TransactionStmt": TWO_PHASE,
}
WARNING = "SET CONSTRAINTS can only be used in transaction blocks"
# Six node families. Only COMMIT/ROLLBACK PREPARED from TransactionStmt.
# All successful DECLAREs in this set hold a single integer constant.
REVIEWED = "e1f1b17f36af89596310a2551a4f98a9fd822dc51bbc6322db44f3ec9a4d919c"
_authorized = set()


def is_session(row):
    node = row["nativeNodeOrState"]
    return node in PROFILES and (node != "TransactionStmt" or bool(
        re.match(r"\s*(COMMIT|ROLLBACK)\s+PREPARED\b", row["sql"], re.I)))


def authorize(rows):
    """Pin both spellings before executing reviewed autocommit commands."""
    def sha(text):
        return hashlib.sha256(text.encode()).hexdigest()
    _authorized.clear()
    chosen = [r for r in rows if r["native"] == "accepted" and is_session(r)]
    triples = sorted((r["nativeNodeOrState"], sha(r["sql"]), sha(r["canonical"])) for r in chosen)
    require(len(chosen) == 347 and sha(json.dumps(triples)) == REVIEWED, "changed session population")
    _authorized.update(text for r in chosen for text in (r["sql"], r["canonical"]))


def _expected(node, text, code):
    success = code == "00000"
    tags = {"DeclareCursorStmt": "DECLARE CURSOR", "ClosePortalStmt": "CLOSE CURSOR ALL",
            "ConstraintsSetStmt": "SET CONSTRAINTS"}
    portal = None
    if success and node == "DeclareCursorStmt":
        m = re.fullmatch(r'\s*DECLARE\s+"?(\w+)"?\s+CURSOR\s+WITH\s+HOLD\s+FOR\s+SELECT\s+\d+\s*;?\s*', text, re.I)
        require(m, ("unreviewed held cursor", text))
        portal = {"name": m.group(1), "hold": True, "binary": False, "columns": [["?column?", 23]]}
    return {"sqlstate": code, "tag": tags[node] if success else None, "portal": portal,
            "warnings": ["25P01"] if node == "ConstraintsSetStmt" else []}


def probe(conn, text, contract, expected):
    """Compare one reviewed statement, restoring an empty portal inventory."""
    import psycopg
    from psycopg import sql
    require(text in _authorized and conn.autocommit and conn.info.server_version == 160015,
            "session probe needs a reviewed command and PG 16.15 autocommit")
    require(conn.execute("""SELECT current_database()='postgres'
        AND current_setting('transaction_read_only')='off'
        AND NOT EXISTS (SELECT FROM pg_cursors WHERE name <> '')
        AND NOT EXISTS (SELECT FROM pg_prepared_xacts)
        AND NOT EXISTS (SELECT FROM pg_class WHERE relnamespace='public'::regnamespace
                      OR relnamespace=pg_my_temp_schema())""", prepare=False).fetchone()[0], "dirty session")
    warnings = []

    def notice(d):
        warnings.append((d.sqlstate, d.message_primary))

    tag, state, portal = None, "00000", None
    conn.add_notice_handler(notice)
    try:
        try:
            result = conn.execute(text, prepare=False)
            tag = result.statusmessage
            require(not result.description, (text, tag))
        except psycopg.Error as e:
            state = e.sqlstate
        require(state == expected, (text, state, expected))
        require(warnings == [("25P01", w) for w in contract.get("warnings", [])], (text, warnings, contract))
        active = conn.execute("SELECT name,is_holdable,is_binary FROM pg_cursors WHERE name <> ''", prepare=False).fetchall()
        if state == "00000":
            require(contract["outputColumns"] == [], contract)
            if contract["profile"] == CURSOR:
                after = contract["outputCursorState"]
                require(after["transaction"] == "idle" and not after["readOnly"]
                        and len(after["cursors"]) == len(active), (text, after, active))
                if active:
                    (name, hold, binary), = active
                    saved, = after["cursors"]
                    require(saved["committed"] and saved["position"] == "before" and
                            saved["sql"].strip().rstrip(";") == text.strip().rstrip(";"), (text, saved))
                    fetch = sql.SQL("FETCH FORWARD 0 FROM {}").format(sql.Identifier(name))
                    cols = [[c.name, c.type_code] for c in conn.execute(fetch).description]
                    require(cols == [[c["name"], {"int32": 23}[c["type"]]] for c in saved["outputColumns"]],
                            (text, saved, cols))
                    portal = {"name": name, "hold": hold, "binary": binary, "columns": cols}
            else:
                after = contract["outputTransactionControl"]
                require(after["transaction"] == "idle" and not after["constraints"], after)
        else:
            require(not active, (text, active))
        return {"initialSession": {"sqlstate": state, "tag": tag, "portal": portal,
                                   "warnings": [code for code, _ in warnings]}}
    finally:
        conn.remove_notice_handler(notice)
        if conn.execute("SELECT EXISTS (SELECT FROM pg_cursors WHERE name <> '')", prepare=False).fetchone()[0]:
            conn.execute("CLOSE ALL", prepare=False)


def validate(receipt, row):
    node = row["nativeNodeOrState"]
    contract = row["emptyCatalogContract"]
    state = "00000" if contract["status"] == "valid" else contract["code"].removeprefix("postgresql.")
    require(is_session(row) and contract["profile"] == PROFILES[node] and
            receipt.get("initialSession") == _expected(node, row["sql"], state)
            == _expected(node, row["canonical"], state), (row["sql"], receipt))


def previous_prepared(row, fresh):
    """Require the inferred signature and saved SQL to match the stock session."""
    extra = {"priorDiagnostic", "contextCommand", "externalConditions"}
    require({k: v for k, v in row.items() if k not in extra} ==
            {k: v for k, v in fresh.items() if k not in extra}, (row, fresh))
    expected = (dict(rule="parameter-gap", sqlstate="42P18", position=1, used=2) if "diagnostic" in fresh
                else dict(rule="infer-parameter", sqlstate=None, position=1, parameterType="INTEGER"))
    require(row["contextCommand"] == expected and row["externalConditions"] and
            row["priorDiagnostic"]["code"] == "prepare_inference", row)
    return dict(assurance=row["assurance"], status="unsupported", evidence="none",
                diagnostic=row["priorDiagnostic"], profile=row["profile"])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--local-bin", type=Path, required=True)
    args = parser.parse_args()

    def report(text, tier, status, code=None, extra=()):
        p = subprocess.run([args.binary, "--assurance", tier, *extra], input=text, text=True,
                           capture_output=True, timeout=30)
        result = json.loads(p.stdout)
        require((p.returncode, result["status"]) == (EXIT_CODES[status], status), (text, result))
        if code:
            require(result["diagnostic"]["code"] == code, (text, result))
        return result

    cases = [
        ("CLOSE ALL", None), ("CLOSE c", "34000"), ("FETCH NEXT IN c", "34000"),
        ("MOVE BACKWARD ALL IN c", "34000"), ("DECLARE c CURSOR FOR SELECT 1", "25P01"),
        ("DECLARE c CURSOR WITH HOLD FOR SELECT 1", None),
        ("DECLARE c SCROLL CURSOR FOR SELECT generate_series(1,3) AS g", "25P01"),
        ("DECLARE c CURSOR FOR SELECT 1 INTO no_table", "42601"),
        ("DECLARE c SCROLL NO SCROLL CURSOR FOR SELECT * FROM no_table", "42P11"),
        ("DECLARE c ASENSITIVE INSENSITIVE CURSOR FOR SELECT * FROM no_table", "42P11"),
        ("DECLARE c CURSOR FOR SELECT min(i) FROM no_table FOR UPDATE", "42P01"),
        ("DECLARE c CURSOR FOR SELECT * FROM no_table TABLESAMPLE SYSTEM (50)", "42P01"),
        ("DECLARE c CURSOR FOR SELECT * FROM no_schema.t", "42P01"),
        ("DECLARE c CURSOR WITH HOLD FOR SELECT * FROM no_table a, no_table b FOR SHARE OF a", "42P01"),
        ("DECLARE c CURSOR WITH HOLD FOR SELECT no_function()", "42883"),
        ("LOCK TABLE no_table IN SHARE MODE NOWAIT", "25P01"),
        ("SET CONSTRAINTS ALL DEFERRED", None), ("SET CONSTRAINTS ALL IMMEDIATE", None),
        ("SET CONSTRAINTS no_constraint DEFERRED", "42704"),
        ("SET CONSTRAINTS no_schema.c IMMEDIATE", "3F000"),
        ("COMMIT PREPARED 'no such gid'", "42704"), ("ROLLBACK PREPARED 'no such gid'", "42704"),
    ]
    added = [
        ("DECLARE c CURSOR FOR SELECT * FROM pg_catalog.pg_class", "25P01"),
        ("DECLARE p NO SCROLL CURSOR FOR SELECT $1::int AS bound", "42P02"),
        ("DECLARE q CURSOR FOR SELECT 1 WHERE EXISTS (SELECT id FROM people FOR UPDATE)", "42P01"),
        ("DECLARE c SCROLL CURSOR FOR SELECT GROUP BY DEFAULT;", "42601"),
        ("DECLARE local_cursor CURSOR WITH HOLD FOR SELECT $1", "42P02"),
        ("SET CONSTRAINTS pg_class_oid_index DEFERRED", "42809"),
        ("SET CONSTRAINTS postgres.near.fk, near.fk DEFERRED", "3F000"),
        ("SET CONSTRAINTS wrong.near.fk IMMEDIATE", "0A000"),
    ]
    cases.extend(added)
    with connection(args) as pg, tempfile.TemporaryDirectory() as tmp:
        require(native(pg, "SHOW server_version_num") == "160015", "wrong PostgreSQL version")
        # The projection can exclude a pg_catalog constraint only when its
        # name is absent from the stock relation inventory.
        require(native(pg, """SELECT NOT EXISTS (
            SELECT FROM pg_constraint c LEFT JOIN pg_class r
            ON r.oid=c.conindid AND r.relname=c.conname AND r.relnamespace=c.connamespace
            WHERE c.connamespace='pg_catalog'::regnamespace AND (r.oid IS NULL OR c.condeferrable)
        )""") == "t", "stock constraint or backing index changed")
        for text, state in cases:
            p = subprocess.run([args.binary, "--postgres-typed"], input=text, text=True,
                               capture_output=True, check=True, timeout=30)
            item, = json.loads(p.stdout)["statements"]
            for form in (text, item["canonical"]):
                native(pg, form, state)
                code = "postgresql." + state if state else None
                result = report(form, "contract", "invalid" if state else "valid", code)
                checked = report(form, "checked", "rejected" if state else "checked", code)
                require(item["static"]["status"] == result["status"] and
                        item["static"].get("diagnostic", {}).get("code") == code and
                        item["static"]["profile"] == result["profile"] == checked["profile"],
                        (form, item, result))
                if state == "42P11" or text == "DECLARE c CURSOR FOR SELECT 1 INTO no_table":
                    # These declarations exclude a transition in every live
                    # session, independently of the fresh portal inventory.
                    facts = result["staticContract"]
                    require(facts == checked["staticContract"] == item["static"]["staticContract"]
                            and facts["kind"] == "cursor-transition" and facts["excluded"] == code
                            and facts["requiresLiveSession"] and facts["conditions"], (form, result))
                else:
                    require(result["externalConditions"], (form, result))
                if form.upper().startswith("SET CONSTRAINTS"):
                    require(result["warnings"] == [WARNING], (form, result))
                if not state and result["profile"] == CURSOR:
                    cursors = result["outputCursorState"]["cursors"]
                    require(not cursors if text == "CLOSE ALL" else len(cursors) == 1 and
                            cursors[0]["committed"] and cursors[0]["position"] == "before", result)

        # Presence of a snapshot, even an empty one, opts out of the projection.
        path = Path(tmp) / "context.json"
        path.write_text('{"tables":[]}')
        unconditional = report("CLOSE ALL", "contract", "valid", extra=["--schema", path])
        require("outputCursorState" not in unconditional, unconditional)
        for tier, status in (("contract", "valid"), ("checked", "checked")):
            conditional = report("CLOSE c", tier, status, extra=["--schema", path])
            require(conditional["profile"] == "sqlean-pg16-named-cursor-v0.1" and
                    conditional["staticContract"]["requiresPortal"] == "c" and
                    conditional["cursorEffect"]["whenAbsent"] == "excluded" and
                    "outputCursorState" not in conditional, conditional)
        for text, status, code in [("SET CONSTRAINTS ALL IMMEDIATE", "valid", None),
                                   ("COMMIT PREPARED 't'", "invalid", "postgresql.42704")]:
            lookup = report(text, "contract", status, code, ["--schema", path])
            require(lookup["transactionLookup"] and lookup["externalConditions"] and
                    lookup["staticContract"]["resolution"] == "registration", lookup)
        path.write_text(json.dumps({"tables": [], "cursorState": {
            "transaction": "active", "readOnly": False, "cursors": []}}))
        report("CLOSE c", "contract", "invalid", "cursor_missing", ["--schema", path])
        report("DECLARE c CURSOR FOR SELECT 1", "contract", "valid", extra=["--schema", path])
        path.write_text('{"tables":[]}')
        rich = Path(tmp) / "variables.json"
        rich.write_text(json.dumps({"tables": [], "rawModeVariables": ["v"]}))
        for text, code in added:
            if text.startswith("DECLARE "):
                row = report(text, "contract", "invalid", "postgresql." + code, ["--schema", path])
                require(row["externalConditions"] and not row["cursorDeclaration"]["opened"], row)
            elif text.startswith("SET CONSTRAINTS") and code in ("3F000", "0A000"):
                row = report(text, "contract", "invalid", "postgresql." + code, ["--schema", path])
                require(row["externalConditions"] and row["transactionLookup"]["sqlstate"] == code, row)
            elif text.startswith("SET CONSTRAINTS") and code == "42809":
                for tier, status in (("contract", "invalid"), ("checked", "rejected")):
                    prior = report(text, tier, "unsupported", "transaction_control_environment", ["--schema", rich])
                    row = report(text, tier, status, "postgresql." + code, ["--schema", path])
                    require(row["snapshotObligation"] == prior["diagnostic"] and row["externalConditions"]
                            and row["staticContract"]["resolution"] == "registration" and row["warnings"], row)
            else:
                report(text, "contract", "unsupported", extra=["--schema", path])
        state_path = Path(tmp) / "registry.json"
        for source, name, count in [
            ("PREPARE untyped AS SELECT $1::int", "untyped", 1),
            ("PREPARE inferred(int) AS SELECT $2::int", "inferred", 2),
        ]:
            item, = json.loads(subprocess.check_output(
                [args.binary, "--postgres-typed"], input=source, text=True, timeout=30))["statements"]
            for text in [source, item["canonical"]]:
                out = report(text, "contract", "valid")
                checked = report(text, "checked", "checked")
                if count == 1:
                    previous_prepared(report(text, "contract", "valid", extra=["--schema", path]), out)
                    previous_prepared(report(text, "checked", "checked", extra=["--schema", path]), checked)
                else:
                    for tier, stock in (("contract", out), ("checked", checked)):
                        prior = report(text, tier, "unsupported", "prepare_inference", ["--schema", rich])
                        row = report(text, tier, stock["status"], extra=["--schema", path])
                        require(row["snapshotObligation"] == prior["diagnostic"] and row["externalConditions"]
                                and row["outputPreparedState"] == stock["outputPreparedState"]
                                and row["inferredPosition"] == count, row)
                saved = out["outputPreparedState"]
                entry, = saved["statements"]
                require(checked["outputPreparedState"] == saved and entry["sql"].strip() == text.strip() and
                        out["inferredPosition"] == count and entry["parameterTypes"] == ["INTEGER"] * count,
                        (source, entry))
                if text == source:
                    require(item["static"]["inferredPosition"] == count, item)
                state_path.write_text(json.dumps(saved))
                extra = ["--prepared-state", state_path]
                execute = "EXECUTE " + name + ("(7)" if count == 1 else "(6,7)")
                executed = report(execute, "contract", "valid", extra=extra)
                require(executed["outputColumns"] == entry["outputColumns"] and
                        executed["outputPreparedState"] == saved, (execute, executed))
                discard = "DEALLOCATE " + name
                require(report(discard, "contract", "valid", extra=extra)["outputPreparedState"] ==
                        {"statements": []}, name)
                entry["parameterTypes"][-1] = "TEXT"
                state_path.write_text(json.dumps(saved))
                report(execute, "contract", "invalid", "prepared_registry", extra)
                observation = native(pg, text.rstrip(";") + "; SELECT parameter_types::text FROM "
                                     "pg_prepared_statements;" + execute + ";" + discard +
                                     "; SELECT count(*) FROM pg_prepared_statements")
                require(observation.splitlines() == ["{" + ",".join(["integer"] * count) + "}", "7", "0"],
                        (text, observation))
        hole = "PREPARE hole AS SELECT $2::int"
        repeated = "PREPARE repeat_arg AS SELECT $1::int, $1::text"
        rejected = report(hole, "contract", "invalid", "postgresql.42P18")
        previous_prepared(report(hole, "contract", "invalid", "postgresql.42P18", ["--schema", path]), rejected)
        require("inferredPosition" not in rejected, rejected)
        accepted = report(repeated, "contract", "valid")
        previous_prepared(report(repeated, "contract", "valid", extra=["--schema", path]), accepted)
        require(accepted["inferredPosition"] == 1, accepted)
        saved = accepted["outputPreparedState"]
        entry, = saved["statements"]
        state_path.write_text(json.dumps(saved))
        extra = ["--prepared-state", state_path]
        execute = "EXECUTE repeat_arg(7)"
        executed = report(execute, "contract", "valid", extra=extra)
        require(entry["parameterTypes"] == ["INTEGER"] and
                [c["type"] for c in entry["outputColumns"]] == ["int32","text"] and
                executed["outputColumns"] == entry["outputColumns"], executed)
        entry["parameterTypes"] = ["TEXT"]
        state_path.write_text(json.dumps(saved))
        report(execute, "contract", "invalid", "prepared_registry", extra)
    print(f"Checked {len(cases)} fresh-session pairs, explicit snapshots and stock catalog boundaries")


if __name__ == "__main__":
    main()
