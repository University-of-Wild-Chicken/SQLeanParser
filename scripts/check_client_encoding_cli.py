#!/usr/bin/env python3
"""PostgreSQL 16.15 client encoding negotiation in session and role settings."""

import argparse
from collections import Counter
from copy import deepcopy
from pathlib import Path
from tempfile import TemporaryDirectory

from psycopg.pq import DiagnosticField, ExecStatus

from check_address_production_pairs_cli import checked_report, digest
from check_assurance_cli import EXE
from check_database_role_actions_cli import FULL, owners
from check_initial_database_transitions_cli import local_cluster
from check_partial_privileges_cli import images, issue
from check_postgresql_grammar_cli import require
from check_role_attribute_actions_cli import SEED
from check_role_boolean_settings_cli import check
from check_role_prerequisites_cli import paired
from check_session_actions_cli import native
from check_session_role_resolution_cli import observe, settings
from check_setting_prerequisites_cli import entry
from check_stock_settings_cli import compare

KEY = "client_encoding"


def population(db):
    require(db.execute("SHOW server_encoding").fetchone() == ("UTF8",), "requires UTF8")
    names = [name for name, in db.execute("""
        SELECT pg_encoding_to_char(i) FROM generate_series(0,100) AS i
         WHERE pg_encoding_to_char(i) <> '' ORDER BY i
    """)]
    require(len(names) == 42 and names[7] == "MULE_INTERNAL", names)
    aliases = ["unicode", "MS_KANJI", "Shift-JIS", "KOI8", "tcvn-5712", "tcvn",
               "abc", "VSCII", "alt", "win", "latin-1", "utf-8", "WiN_1252",
               "utf8" + "-" * 59 + "x", "utf8" + "-" * 58 + "éx", "uüTf8"]
    aliases += [f"ISO-8859-{i}" for i in [1, 2, 3, 4, 9, 10, 13, 14, 15, 16]]
    aliases += [f"Windows-{i}" for i in [866, 874, 932, 936, 949, 950, *range(1250, 1259)]]
    aliases += [f"win{i}" for i in (932, 936, 949, 950)]
    unknown = ["", "not_an_encoding", "utf8" + "-" * 58 + "x", "-" * 60 + "utf8", "UTF_16"]
    require(len(set(names + aliases + unknown)) == len(names + aliases + unknown), "duplicate encoding")
    return names + aliases, unknown


def session_query(db, query, commit=False):
    # Some PostgreSQL encodings have no Python codec. Keep the observations
    # at the libpq byte level and restore UTF8 before using the SQL driver.
    run = db.pgconn.exec_
    require(run(b"BEGIN").status == ExecStatus.COMMAND_OK, "session transaction")
    committed = False
    try:
        command = run(query.encode())
        if command.status == ExecStatus.FATAL_ERROR:
            code = command.error_field(DiagnosticField.SQLSTATE).decode()
            return code, None, None
        require(command.status == ExecStatus.COMMAND_OK, (query, command.error_message))
        r = run(b"SHOW client_encoding")
        require(r.status == ExecStatus.TUPLES_OK and r.ntuples == 1, query)
        display = r.get_value(0, 0).decode()
        if commit:
            require(run(b"COMMIT").status == ExecStatus.COMMAND_OK, query)
            committed = True
            expected = "UTF8" if query.startswith("SET LOCAL") else display
            require(run(b"SHOW client_encoding").get_value(0, 0).decode() == expected, (query, expected))
        return "00000", command.command_status.decode(), display
    finally:
        if committed:
            require(run(b"RESET client_encoding").status == ExecStatus.COMMAND_OK, "reset")
        else:
            require(run(b"ROLLBACK").status == ExecStatus.COMMAND_OK, "rollback")
        require(db.execute("SHOW client_encoding").fetchone() == ("UTF8",), "session leak")


def sessions(args, db, path, values, unknown, records, counts):
    login = observe(db)
    state = settings(db, login)
    state["entries"].append(entry(KEY, "UTF8"))
    for label, env in (("stock", dict(tables=[])), ("snapshot", dict(tables=[], sessionSettings=state))):
        choices = [v for v in values if label == "stock" or v.lower() not in ("utf8", "utf-8", "unicode")]
        queries = [f"SET NAMES '{v}'" for v in choices]
        queries += [f"""SET LOCAL "CLIENT_ENCODING" TO '{v}'""" for v in choices + unknown]
        forms, docs = paired(args.binary, path, env, queries)
        seen = set()
        for q, form, doc in zip(queries, forms, docs, strict=True):
            obs = session_query(db, q)
            require(session_query(db, form, commit=True) == obs, ("encoding roundtrip", q, form))
            code, tag, display = obs
            records.append((label, q, form, obs))
            counts[code] += 1
            if args.baseline:
                reason = "guc_catalog" if label == "stock" else "guc.scope"
                require(issue(doc) == "deferred" and doc["diagnostic"]["code"] == reason,
                        (label, q, doc.get("diagnostic")))
                continue
            require(issue(doc) == code and any("UTF8 database" in x for x in doc["externalConditions"]), (q, doc))
            if label == "stock":
                compare(args, db, KEY, q, doc, (code, tag, display, "UTF8", "UTF8", ["UTF8"]), "ROLLBACK")
            elif display is not None:
                expected = deepcopy(state)
                e = expected["entries"][-1]
                e["current"] = dict(display=display, overridden=True)
                if not q.startswith("SET LOCAL"):
                    e["onCommit"] = e["current"]
                require(doc["outputSessionSettings"] == expected and doc["commandTag"] == tag, (q, display))
            else:
                require("outputSessionSettings" not in doc, q)
            if code not in seen:
                for text in (q, form):
                    checked_report(args.binary, path, text, doc)
                seen.add(code)


def guards(args, db, path, inventory, state):
    bad = ["ALTER ROLE ALL SET NAMES 'MULE_INTERNAL'",
           "ALTER USER CURRENT_USER IN DATABASE missing_db SET NAMES 'invalid_name'",
           "ALTER ROLE ALL IN DATABASE postgres SET client_encoding TO 'MULE_INTERNAL'"]
    forms, docs = paired(args.binary, path, dict(tables=[], objectOwners=inventory), bad)
    for q, form, doc, code in zip(bad, forms, docs, ["42501", "3D000", "42501"], strict=True):
        require(native(db, q) == native(db, form) == (code, None) and issue(doc) == code, (q, code, doc))
    queries = ["ALTER ROLE CURRENT_USER SET client_encoding FROM CURRENT", "ALTER ROLE peer SET NAMES 'UTF8'"]
    _, docs = paired(args.binary, path, dict(tables=[]), queries)
    if not args.baseline:
        from check_stock_role_settings_cli import stock_controls, stored
        require(issue(docs[1]) == "42704", "missing target role")
        docs = stock_controls(args.binary, path, queries, docs, [
            stored(KEY, "UTF8"), "72ffe7908f3b7f48e1277622c4f96d5d334d38f3d3f73fbf67fe02723b736499"])
    require(all(issue(d) == "deferred" for d in docs), "missing role evidence")
    different = deepcopy(state)
    different["entries"] += [entry("server_encoding", "LATIN1", context="internal"), entry(KEY, "LATIN1")]
    _, docs = paired(args.binary, path, dict(tables=[], sessionSettings=different),
                     ["SET NAMES 'EUC_TW'", "ALTER ROLE CURRENT_USER SET NAMES 'EUC_TW'"])
    require(all(issue(d) == "deferred" for d in docs), "foreign server encoding")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--local-bin", required=True)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--baseline", action="store_true")
    args = parser.parse_args()
    records, counts = [], Counter()
    with local_cluster(args.local_bin) as db, TemporaryDirectory() as tmp:
        path = Path(tmp) / "encoding.json"
        require(db.info.server_version == 160015, db.info.server_version)
        values, unknown = population(db)
        sessions(args, db, path, values, unknown, records, counts)
        print("Session encodings", len(records), dict(sorted(counts.items())), digest(records))
        require(len(records) == 352 and counts == {"00000": 338, "0A000": 4, "22023": 10}
                and digest(records) == "0348713dfec7ec22c3bc9875697b685fe141f6fb467cf608f38e7080be5bc9b0",
                (counts, digest(records)))
        db.execute(SEED)
        db.execute("CREATE DATABASE witness_1 OWNER pw_client")
        login = observe(db)
        with db.transaction(force_rollback=True):
            db.execute("SET LOCAL ROLE pw_client")
            db.execute("ALTER ROLE CURRENT_USER SET client_encoding TO 'UTF-8'")
            inventory = owners(db)
            state = settings(db, login)
            guards(args, db, path, inventory, state)
            snapshots = [("implicit", dict(tables=[])), ("session", dict(tables=[], sessionSettings=state)),
                         *images(inventory, direct=True), ("full", db.execute(FULL).fetchone()[0])]
            edits = [f"ALTER ROLE CURRENT_USER SET NAMES '{v}'" for v in values + unknown]
            edits += [f"""ALTER USER CURRENT_ROLE SET "CLIENT_ENCODING" TO '{v}'""" for v in values + unknown]
            for key, env in snapshots:
                check(args, db, path, key, env, edits, records, counts)
            owned = [f"ALTER ROLE ALL IN DATABASE witness_1 SET NAMES '{v}'"
                     for v in ["MS_KANJI", "wrong", "MULE_INTERNAL"]]
            check(args, db, path, "owned", dict(tables=[], objectOwners=inventory), owned, records, counts)
            require(db.execute("SHOW client_encoding").fetchone() == ("UTF8",), "role changed session")
    require(len(records) == 1459 and counts == {"00000": 1371, "0A000": 17, "22023": 71, "changed": 1033}
            and digest(records) == "55de3047893e8e04cf672e7c837c1fcc56f9358853117966aa72285dea7b275d",
            (counts, digest(records)))
    print("Client encodings", len(records), dict(sorted(counts.items())), digest(records))


if __name__ == "__main__":
    main()
