#!/usr/bin/env python3
"""Compare Library load grammar pairs against isolated PostgreSQL 16.15 catalogs."""
import argparse
from collections import Counter
from copy import deepcopy
from pathlib import Path
from tempfile import TemporaryDirectory

import psycopg

from check_address_production_pairs_cli import checked_report, digest
from check_assurance_cli import EXE
from check_domain_production_pairs_cli import typed
from check_initial_database_transitions_cli import local_cluster
from check_postgresql_production_pairs_cli import probes

IDS = [114]
PIN = "e63452ff6e40e2ab4ae829cc5289b1f5f795d8510d33d580d7798aded4a22a18"
EXCLUDED = set()
OUTCOMES = {
    "absent": "ddd92db4675a0b4f15f7589939e31a5bebbc9dd7fd263f6a992e331870197289",
    "denied": "335ee92489cb9aca1fa8ea79fd87fa6fdc173401b6acefd2a8f1441a91c6ca72",
    "cold": "fe83d239156eb581a54e8242fa465a96f362ad579e262ad3d32df77917d2ddf8",
    "warm": "fe83d239156eb581a54e8242fa465a96f362ad579e262ad3d32df77917d2ddf8"
}


def authorize(pairs):
    if digest(pairs) != PIN or [i for i, _, _ in pairs] != IDS:
        raise AssertionError("Unreviewed Library load statements")


def scenarios(db):
    # Both the file identity and native path come from the disposable
    # PostgreSQL 16 server. No external or user-provided module is loaded.
    root, = db.execute("SELECT setting FROM pg_config WHERE name='PKGLIBDIR'").fetchone()
    module = Path(root) / "auto_explain.so"
    if not module.is_file() or module.resolve().parent != Path(root).resolve():
        raise AssertionError("Packaged PostgreSQL auto_explain.so required")
    db.execute("CREATE ROLE load_observer")
    with TemporaryDirectory() as tmp:
        location = Path(tmp).resolve()
        yield "absent", (db, "absent", location)
        (location / "value_1.so").symlink_to(module)
        yield "denied", (db, "denied", location)
        yield "cold", (db, "cold", location)
        yield "warm", (db, "warm", location)


def inventory(case):
    db, mode, location = case
    actor = "load_observer" if mode == "denied" else db.info.user
    superuser, = db.execute("SELECT rolsuper FROM pg_roles WHERE rolname=%s", (actor,)).fetchone()
    present = (location / "value_1.so").is_file()
    entry = dict(identity="auto_explain.so", spellings=["value_1", "$libdir/auto_explain"], loadable=True)
    return dict(tables=[], libraryLoadState=dict(superuser=superuser, libraries=[entry] if present else [],
                absent=[] if present else ["value_1"], loaded=["auto_explain.so"] if mode == "warm" else []))


def controls(mode, state):
    if mode == "cold":
        text = "LOAD 'value_1'"
        incompatible = deepcopy(state)
        incompatible["libraryLoadState"]["libraries"][0]["loadable"] = False
        yield text, incompatible, "unsupported"
        incompatible["libraryLoadState"]["loaded"] = ["auto_explain.so"]
        yield text, incompatible, "valid"
        conflict = deepcopy(state)
        conflict["libraryLoadState"]["absent"] = ["value_1"]
        yield text, conflict, "invalid"
        yield text, dict(tables=[], libraryLoadState=dict(superuser=True, libraries=[], absent=[], loaded=[])), "unsupported"


def observe(case, sql):
    db, mode, location = case
    if sql not in ("LOAD 'value_1'", "LOAD 'value_1';"):
        raise AssertionError("Unexpected LOAD request")
    expected, = db.execute("SELECT current_setting('data_directory')").fetchone()
    query = "SELECT current_setting('auto_explain.log_min_duration',true)"
    with psycopg.connect(host=db.info.host, port=db.info.port, user=db.info.user, dbname=db.info.dbname,
                         autocommit=True, prepare_threshold=None) as session:
        if session.execute("""SELECT current_setting('data_directory')=%s AND current_setting('listen_addresses')=''
            AND inet_server_addr() IS NULL AND inet_client_addr() IS NULL AND current_database()='postgres'
            AND current_user=session_user AND current_user='sqlean_test'""", (expected,)).fetchone() != (True,):
            raise AssertionError("Unexpected server or database")
        session.execute("SET statement_timeout='8s'")
        assert session.execute(query).fetchone() == (None,)
        session.execute("SELECT set_config('dynamic_library_path',%s,false)", (str(location),))
        if mode == "denied":
            session.execute("SET ROLE load_observer")
        if mode == "warm":
            session.execute("LOAD '$libdir/auto_explain'")
            session.execute("SET auto_explain.log_min_duration='123ms'")
        try:
            with session.transaction(force_rollback=True):
                session.execute(sql)
        except psycopg.Error as exc:
            assert session.execute(query).fetchone() == (None,)
            return exc.sqlstate, None
        assert session.execute(query).fetchone() == (("123ms" if mode == "warm" else "-1"),)
        after = inventory(case)["libraryLoadState"]
        after["loaded"] = ["auto_explain.so"]
        return "00000", after


def compact(i, item):
    doc = item["static"]
    contract = doc["staticContract"]
    assert contract["kind"] == "library-load-prerequisites"
    assert contract["filename"] == item["ast"]["loadLibrary"]["filename"]
    assert contract["searchPath"] and contract["macroValid"]
    assert "libraryLoadState" in contract["obligations"] and contract["conditions"]
    from check_cluster_lookup_cli import restore
    assert restore(doc, "58P01")["diagnostic"]["code"] == "load.session"
    assert "outputLibraryLoadState" not in doc


def compare(i, doc, observed):
    code, after = observed
    assert "staticContract" not in doc
    if code == "00000":
        assert doc["status"] == "valid" and doc["outputLibraryLoadState"] == after, doc
    else:
        assert doc["status"] == "invalid" and doc["diagnostic"]["code"] == "postgresql." + code, (code, doc)
        assert "outputLibraryLoadState" not in doc


def run(path, db):
    catalog = probes() + probes(True)
    assert all(catalog[i]["mode"] == "default" for i in IDS)
    sql = [catalog[i]["sql"] for i in IDS]
    left = typed(EXE, path, sql, {"tables": []})
    canonical = [r["canonical"] for r in left]
    pairs = list(zip(IDS, sql, canonical, strict=True))
    authorize(pairs)
    right = typed(EXE, path, canonical, {"tables": [], "rawModeVariables": []})
    for (i, s, _), a, b in zip(pairs, left, right, strict=True):
        assert a["ast"] == b["ast"] and a["static"] == b["static"], i
        compact(i, a)
        checked_report(EXE, path, s, a["static"])
    fresh = typed(EXE, path, sql + canonical, None)
    successes = set()
    for mode, conn in scenarios(db):
        state = inventory(conn)
        for text, env, expected in controls(mode, state):
            item, = typed(EXE, path, [text], env)
            assert item["static"]["status"] == expected
        left = typed(EXE, path, sql, state)
        right = typed(EXE, path, canonical, state)
        results = []
        for n, ((i, s, c), a, b) in enumerate(zip(pairs, left, right, strict=True)):
            actual = observe(conn, s)
            assert actual == observe(conn, c) and a["static"] == b["static"], (mode, i)
            compare(i, a["static"], actual)
            if mode == "absent":
                for doc in (fresh[n]["static"], fresh[n+len(IDS)]["static"]):
                    assert doc["status"] == a["static"]["status"] and "staticContract" not in doc, (i, doc)
                    if actual[0] != "00000":
                        assert doc["diagnostic"]["code"] == "postgresql." + actual[0], (i, doc, actual)
            if i in set(IDS):
                checked_report(EXE, path, c, a["static"])
            if actual[0] == "00000":
                successes.add(i)
            results.append((i, actual[0]))
        assert inventory(conn) == state and digest(results) == OUTCOMES[mode], mode
        print("Library load", mode, dict(Counter(code for _, code in results)))
    assert successes == set(IDS) - EXCLUDED, successes


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--local-bin", required=True)
    args = parser.parse_args()
    with local_cluster(args.local_bin) as db, TemporaryDirectory() as tmp:
        run(Path(tmp) / "schema.json", db)


if __name__ == "__main__":
    main()

