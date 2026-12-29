#!/usr/bin/env python3
"""Compare decimal TIME ZONE inputs and persistent defaults on PostgreSQL 16.15."""
import argparse
from collections import Counter
from copy import deepcopy
from pathlib import Path
from tempfile import TemporaryDirectory

from check_address_production_pairs_cli import checked_report, digest
from check_assurance_cli import EXE
from check_database_role_actions_cli import FULL, owners
from check_domain_production_pairs_cli import typed
from check_initial_database_transitions_cli import local_cluster
from check_owner_actions_cli import apply
from check_partial_privileges_cli import images
from check_postgresql_grammar_cli import require
from check_role_attribute_actions_cli import SEED
from check_role_prerequisites_cli import paired
from check_session_actions_cli import catalog, effect, native
from check_session_role_resolution_cli import observe as login_image, settings
from check_session_setting_pairs_cli import snapshot
from check_stock_settings_cli import compare, current, observe
from check_vendored_postgresql_cli import collect

# SQL quoted numbers pass through the same check hook as number tokens.
ORIGINAL = ["set timezone to '0';", "SET TIME ZONE '-1.5';", "set time zone '+00';",
            "set time zone '+10';", "set timezone to '-08';"]
VALUES = ["-0.0", "+001", "-08", "1.13", "1.45", "001.2500", "167.999999",
          "-167.999999", "168", "-168", "168.1", "500000", "0.33", "-.9",
          ".0002777777777", ".0002777777778", "-.00027", "+0.00028",
          "1.23e-2", "01.2E+1", "1e-100", "1e+3", " 1.13", "1.", "+.5", "167.99999999999999"]
GUARDS = ["SET TIME ZONE 'CST7CDT,M4.1.0,M10.5.0'", "SET TimeZone TO 'Europe/London'",
          "SET TIME ZONE 'UTC+2'", "SET TIME ZONE '+04:30'", "SET TIME ZONE '1.5 '",
          "SET TIME ZONE '1e-101'", "SET TIME ZONE '1e9999999999'", "SET TIME ZONE '0xAp0'",
          "SET TIME ZONE '.'", "SET TIME ZONE '1e-'", "SET TimeZone FROM CURRENT",
          "ALTER ROLE CURRENT_USER SET TIME ZONE 'Europe/London'",
          "ALTER ROLE CURRENT_USER SET TimeZone FROM CURRENT", "ALTER ROLE missing_actor SET TimeZone TO 14"]


def statements():
    require(set(ORIGINAL).issubset(collect()[2]), "pinned upstream commands missing")
    yield from ORIGINAL
    for n in range(-169, 170):
        yield f"SET TIME ZONE '{n}'"
    for x in VALUES:
        yield f"""SET SESSION "TimeZone" TO '{x}'"""
    for sign in ("", "-"):
        for n in range(100):
            yield f"SET LOCAL TIME ZONE {sign}1.{n:02d}"
        for x in ("0.33", "15.999", "16", "24", "167.99999999", "168", "0.00028", "1.3e-3"):
            yield f"SET TimeZone TO {sign}{x}"


def live(args, db, path, records, checks):
    state = dict(snapshot(db, args.local_bin), phase="active")
    # All hundredths have two written digits. Only the .25 and .75
    # suffixes already had a compact derivation.
    queries = [q for q in statements() if not q.endswith((".25", ".75"))]
    require(len(set(queries)) == len(queries), "duplicate command")
    full = [q for q in queries if q.startswith("SET LOCAL") or q.startswith("SET TimeZone TO ")]
    for label, env, batch in [("compact", dict(tables=[]), queries),
                              ("session", dict(tables=[], sessionSettings=state), full)]:
        forms, reports = paired(args.binary, path, env, batch)
        for i, (q, c, row) in enumerate(zip(batch, forms, reports, strict=True)):
            result = observe(db, "timezone", q)
            require(observe(db, "timezone", c) == result, ("session rendering", q, c))
            code, tag, display, before, after, _ = result
            require(before == after, ("rollback", q))
            checks[label, code] += 1
            records.append((label, q, c, code, tag, display))
            if args.baseline:
                require(row["status"] == "unsupported", (q, row["status"], label))
                continue
            if label == "compact":
                compare(args, db, "timezone", "SET" + q[3:], row, result, "ROLLBACK")
                require(any("binary64" in t for t in row["externalConditions"]), (q, row))
            elif code == "00000":
                output = row["outputSessionSettings"]
                zone = next(e for e in output["entries"] if e["name"].lower() == "timezone")
                copy = deepcopy(output)
                old = next(e for e in state["entries"] if e["name"].lower() == "timezone")
                copy["entries"][output["entries"].index(zone)] = old
                require(copy == state, ("changed unrelated setting", q))
                commit = before if q.startswith("SET LOCAL") else display
                require(row["status"] == "valid" and row["commandTag"] == tag
                        and [zone[k]["display"] for k in ("current", "onCommit", "onRollback")]
                        == [display, commit, before], (q, zone, result))
            else:
                require(row["status"] == "invalid" and row["diagnostic"]["code"] == "postgresql." + code
                        and "outputSessionSettings" not in row, (q, row))
            if i % 53 == 0 or q in ORIGINAL or q.endswith(" 168"):
                for text in (q, c):
                    checked_report(args.binary, path, text, row)
    if not args.baseline:
        for q in ("SET TIME ZONE '1.13'", "SET LOCAL TIME ZONE 1.13", "SET TIME ZONE '168'"):
            row = typed(args.binary, path, [q], dict(tables=[]))[0]["static"]
            compare(args, db, "timezone", q, row, observe(db, "timezone", q, finish="COMMIT"), "COMMIT")
    forms, reports = paired(args.binary, path, dict(tables=[]), GUARDS)
    for q, form, row in zip(GUARDS, forms, reports, strict=True):
        if not args.baseline and q in GUARDS[:2]:
            compare(args, db, "timezone", q, row, observe(db, "timezone", q), "ROLLBACK")
            require(any("stock time zone" in t for t in row["externalConditions"]), (q, row))
        elif not args.baseline and q in ("SET TIME ZONE '+04:30'", "SET TimeZone FROM CURRENT"):
            from check_session_lookup_cli import inspect, observe as session_observe
            require(row["status"] == "valid", (q, row))
            for text in (q, form):
                inspect(row, session_observe(db, None, text))
                checked_report(args.binary, path, text, row)
        elif not args.baseline and q in {GUARDS[2], *GUARDS[4:10]}:
            from check_initial_control_settings_cli import compact_control
            compact_control(db, "timezone", q, form, row)
            for text in (q, form):
                checked_report(args.binary, path, text, row)
        elif not args.baseline and q == "ALTER ROLE CURRENT_USER SET TIME ZONE 'Europe/London'":
            before = catalog(db)
            expected = {("sqlean_test", None): {"TimeZone": "Europe/London"}}
            require(not before[1] and row["status"] == "valid" and not row["catalogUnchanged"]
                    and row["roleEditLookup"]["settings"] ==
                    [dict(role="sqlean_test", database=None, values=["TimeZone=Europe/London"])], (q, row))
            for text in (q, form):
                require(native(db, text) == ("00000", (before[0], expected, before[2])) and catalog(db) == before,
                        ("persistent time zone", text))
                checked_report(args.binary, path, text, row)
        elif not args.baseline and q == "ALTER ROLE CURRENT_USER SET TimeZone FROM CURRENT":
            before = catalog(db)
            expected = {("sqlean_test", None): {"TimeZone": "UTC"}}
            require(not before[1] and current(db, "timezone") == "UTC" and row["status"] == "valid"
                    and row["controlPrincipal"] == dict(rule="current-time-zone", sqlstate="00000")
                    and row["priorDiagnostic"]["code"] == "role.catalog" and not row["catalogUnchanged"]
                    and row["outputCatalog"]["roleCatalog"]["settings"]["rows"] ==
                    [dict(role="sqlean_test", database=None, values=[dict(name="TimeZone", value="UTC")])],
                    (q, row))
            for text in (q, form):
                require(native(db, text) == ("00000", (before[0], expected, before[2])) and catalog(db) == before,
                        ("persistent current time zone", text))
                checked_report(args.binary, path, text, row)
        elif not args.baseline and q == "ALTER ROLE missing_actor SET TimeZone TO 14":
            require(row["status"] == "invalid" and row["diagnostic"]["code"] == "postgresql.42704"
                    and row["standaloneDDL"] == dict(rule="role-setting", sqlstate="42704")
                    and row["priorDiagnostic"]["code"] == "role.catalog" and row["externalConditions"]
                    and row["staticContract"]["kind"] == "role-resolution", (q, row))
            for text in (q, form):
                require(native(db, text) == ("42704", None), ("missing role", text))
                checked_report(args.binary, path, text, row)
        else:
            require(row["status"] == "unsupported", ("unbound command", q, row))


def saved(args, db, path, records, checks):
    db.execute(SEED)
    db.execute("CREATE DATABASE witness_1 OWNER pw_client")
    login = login_image(db)
    edits = [f"ALTER ROLE CURRENT_ROLE SET TIME ZONE '{x}'" for x in VALUES]
    edits += [f"""ALTER USER CURRENT_USER SET "TimeZone" TO '{x}'""" for x in VALUES]
    edits += [f"ALTER ROLE CURRENT_USER SET TIME ZONE {x}" for x in
              ("LOCAL", "DEFAULT", "1.13", "-1.13", "0.33", "-08", "1e1", "168", "-168")]
    with db.transaction(force_rollback=True):
        db.execute("SET LOCAL ROLE pw_client")
        db.execute("ALTER ROLE CURRENT_USER SET TimeZone TO '01.13'")
        db.execute("ALTER ROLE CURRENT_USER SET work_mem TO '12MB'")
        before = catalog(db)
        active = current(db, "timezone")
        inventory = owners(db)
        contexts = [("implicit", dict(tables=[])), ("session-role", dict(tables=[], sessionSettings=settings(db, login))),
                    *images(inventory, direct=True), ("full", db.execute(FULL).fetchone()[0])]
        for label, env in contexts:
            seen = set()
            forms, reports = paired(args.binary, path, env, edits)
            for q, c, row in zip(edits, forms, reports, strict=True):
                code, after = native(db, q)
                require(native(db, c) == (code, after), ("role rendering", q, c))
                value = after[1]["pw_client", None].get("TimeZone") if after else None
                checks["role", code] += 1
                records.append((label, q, c, code, value))
                if args.baseline:
                    require(row["status"] == "unsupported", (label, q, row["status"]))
                    continue
                if code != "00000":
                    require(row["status"] == "invalid" and row["diagnostic"]["code"] == "postgresql." + code
                            and "roleAction" not in row and "outputCatalog" not in row, (q, label, row))
                elif label == "full":
                    output = row["outputCatalog"]
                    rows = output["roleCatalog"]["settings"]["rows"]
                    expected = deepcopy(env)
                    expected["roleCatalog"]["settings"]["rows"] = rows
                    actual = {(r["role"], r["database"]): {v["name"]: v["value"] for v in r["values"]} for r in rows}
                    require(row["status"] == "valid" and output == expected and len(rows) == len(actual)
                            and (before[0], actual, before[2]) == after and row["catalogUnchanged"] is (before == after),
                            ("persistent catalog", q, label))
                else:
                    require(row["status"] == "valid"
                            and apply(before, effect(row["roleAction"], "pw_client")) == after, (label, q, row))
                if code not in seen or q.endswith(" LOCAL"):
                    for text in (q, c):
                        checked_report(args.binary, path, text, row)
                    seen.add(code)
            require(current(db, "timezone") == active and catalog(db) == before, label)
    return len(edits), len(contexts)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--local-bin", type=Path, required=True)
    parser.add_argument("--baseline", action="store_true")
    args = parser.parse_args()
    records, counts = [], Counter()
    with TemporaryDirectory() as tmp, local_cluster(args.local_bin) as db:
        path = Path(tmp) / "schema.json"
        live(args, db, path, records, counts)
        edits, contexts = saved(args, db, path, records, counts)
    require((len(records), edits, contexts, len(GUARDS)) == (1160, 61, 6, 14)
            and counts == {("compact", "00000"): 570, ("compact", "22023"): 12,
                           ("role", "00000"): 282, ("role", "22023"): 84,
                           ("session", "00000"): 210, ("session", "22023"): 2}
            and digest(records) == "e828c4deb2e1709a0faa7b47a91c080f86662df0184050629e71a804f1ceefe5",
            (counts, digest(records)))
    print("Time zone offsets", len(records), edits, contexts, dict(sorted(counts.items())), len(GUARDS), digest(records))


if __name__ == "__main__":
    main()
