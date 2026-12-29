#!/usr/bin/env python3
"""Check the test_extensions.sql polling block against isolated PostgreSQL 16.15."""
import argparse
from concurrent.futures import ThreadPoolExecutor
from contextlib import contextmanager
from hashlib import sha256
import json
from pathlib import Path
import re
from tempfile import TemporaryDirectory
import time

import psycopg

from check_assurance_cli import EXE, ROOT
from check_initial_database_transitions_cli import local_cluster
from check_polymorphic_obligations_cli import typed
from check_polymorphic_source_calls import encoded
from check_postgresql_grammar_cli import require
from check_prepared_materialization_cli import canon
from check_sql_polymorphic_families_cli import assurance


SOURCE = "src/test/modules/test_extensions/sql/test_extensions.sql"
FILE = "aa61a7bc730695243a147e8ffc510733430ff863cf2a658c95b6c12d48916681"
CLIENT = "caefd5be7c632e6d1d4b2a2ce3df2d497d4bf01103c910c144a7bf61150066eb"
TEMPLATE = "73b3c357413d12afbb6ca511c5202eda27c197ff05614f5fc81fe7f4ed951b1d"
# Replace only the PID at its known syntactic position with the literal {pid}.
NORMALIZED = ("863a74bcfaf73c5a87351bac54cb752841b3be0695786d6a4854692d99ca04a6",
              "36f9c2138c5e6e8fa55d97a314b37e808fce674c94d50769ee9879423b74e804")
MAX = 2147483647
LOG = re.compile(r"test_extensions looped (0|[1-9][0-9]*) times")
LABELS = ("source", "canonical")


def digest(text):
    return sha256(text.encode()).hexdigest()


def template():
    text = (ROOT / "fixtures/statement_families/sources/postgres" / SOURCE).read_text()
    lines = text.splitlines(keepends=True)
    client = "".join(lines[53:62])
    body = "".join(lines[55:62]).rstrip()
    require((digest(text), digest(client), digest(body)) == (FILE, CLIENT, TEMPLATE)
            and body.count(":'oldpid'") == 1, "changed upstream polling template")
    return body


def forms(binary, source, pid, initial=0, refresh=True):
    """Expand the psql integer and check both SQL texts before executing either."""
    require(type(pid) is int and 0 < pid <= MAX, pid)
    sent = source.replace(":'oldpid'", f"'{pid}'")
    rendered = canon(binary, sent)
    normalized = (sent.replace(f"'{pid}'", "'{pid}'"),
                  rendered.replace(f'"pid" = {pid})', '"pid" = {pid})'))
    require(tuple(map(digest, normalized)) == NORMALIZED, (sent, rendered))
    if initial:
        require(initial in (MAX - 1, MAX), initial)
        sent = sent.replace("c int = 0;", f"c int = {initial};")
        rendered = rendered.replace("INTEGER := 0;", f"INTEGER := {initial};")
    if not refresh:
        sent = sent.replace("perform pg_stat_clear_snapshot()", "PERFORM 1")
        rendered = rendered.replace('PERFORM "pg_stat_clear_snapshot"()', "PERFORM 1")
    require(canon(binary, sent) == rendered, (sent, rendered))
    return sent, rendered


def receipt(pid, initial, counts):
    result = dict(pid=pid, counter="c", initial=initial, maxClears=MAX - initial,
                  overflowSqlstate="22003", refresh="pg_stat_clear_snapshot", stage="inline-entry")
    if counts is not None:
        n = len(counts) - 1
        require(counts == [1] * n + [0], counts)
        overflow = n > MAX - initial
        result.update(clears=min(n, MAX - initial), logged=None if overflow else initial + n,
                      sqlstate="22003" if overflow else None)
    return result


def check_cli(args, path, pair, pid, initial, refresh):
    """Check the typed script and both direct tiers in every catalog context."""
    contexts = [("fresh", None, True), ("tables", {}, True),
                ("extinct", {"plpgsqlBackendCounts": [0]}, True),
                ("cached", {"plpgsqlBackendCounts": [1, 0]}, True)]
    if initial == MAX - 1:
        # The first increment completes its refresh. The second fails before
        # refreshing. The trace suffix after that failure is never consumed.
        contexts.append(("secondOverflow", {"plpgsqlBackendCounts": [1, 1, 0]}, True))
    if initial == 0 and refresh:
        contexts.append(("limit", {"plpgsqlBackendCounts": [1] * 1023 + [0]}, True))
        malformed = {"empty": [], "unterminated": [1], "multiple": [2, 0], "trailing": [0, 1],
                     "boolean": [True, 0], "scalar": 0, "oversize": [1] * 1024 + [0]}
        contexts.extend((k, {"plpgsqlBackendCounts": v}, False) for k, v in malformed.items())
    results = {}
    for label, extra, complete in contexts:
        schema = None
        if extra is not None:
            path.write_text(json.dumps(dict(tables=[], **extra)))
            schema = path
        expected = None
        if refresh and complete and not args.baseline:
            expected = receipt(pid, initial, (extra or {}).get("plpgsqlBackendCounts"))
        docs = [typed(args.binary, q, schema) for q in pair]
        require(docs[0]["ast"] == docs[1]["ast"] and all(
            d["canonical"].removesuffix(";") == pair[1] for d in docs), (label, pair))
        for query, doc in zip(pair, docs, strict=True):
            result = dict(doc["static"])
            compilation = result.pop("inlineCompilation")
            require(compilation["stage"] == "plpgsql-inline-compilation" and
                    compilation["status"] == "valid" and compilation["source"], (query, compilation))
            for tier, ok, bad in (("contract", "valid", "invalid"), ("checked", "checked", "rejected")):
                direct = assurance(args.binary, query, tier, schema)
                if tier == "contract":
                    require(direct == result, (label, direct, result))
                if expected is None:
                    require(direct["status"] == "unsupported" and "backendPolling" not in direct
                            and direct["diagnostic"]["code"] == "plpgsql_expression", (label, direct))
                    continue
                state = expected.get("sqlstate")
                require(direct["status"] == (bad if state else ok) and direct["externalConditions"]
                        and encoded(direct["backendPolling"]) == encoded(expected), (label, expected, direct))
                if state:
                    require(direct["diagnostic"]["code"] == "postgresql." + state, direct)
                else:
                    require("diagnostic" not in direct, direct)
        results[label] = dict(status=result["status"], backendPolling=result.get("backendPolling"))
    return results


def observe(db, query, expected=None):
    """Capture the sole RAISE LOG, or an exact error before that message."""
    messages = []

    def capture(diag):
        messages.append((diag.severity_nonlocalized, diag.message_primary))

    db.add_notice_handler(capture)
    try:
        db.execute(query)
    except psycopg.Error as exc:
        errors = {"57014": "canceling statement due to statement timeout", "22003": "integer out of range"}
        require(expected in errors and exc.sqlstate == expected and exc.diag.message_primary == errors[expected]
                and not messages, (expected, exc, messages))
        return dict(sqlstate=exc.sqlstate, logged=None)
    finally:
        db.remove_notice_handler(capture)
    (level, message), = messages
    match = LOG.fullmatch(message)
    require(expected is None and level == "LOG" and match, (expected, messages))
    return dict(sqlstate=None, logged=int(match[1]))


def visible(db, pid):
    return db.execute("SELECT count(*) FROM pg_stat_activity WHERE pid=%s", (pid,)).fetchone()[0]


def gone(db, pid):
    """Confirm actual disappearance in autocommit, outside the retained snapshot."""
    require(db.info.transaction_status == psycopg.pq.TransactionStatus.IDLE, db.info.transaction_status)
    deadline = time.monotonic() + 4
    while visible(db, pid):
        require(time.monotonic() < deadline, ("peer did not leave", pid))
        time.sleep(.005)


@contextmanager
def peer(db):
    """Connect only to the temporary postmaster verified by local_cluster."""
    socket = Path(db.info.host).resolve()
    require(socket.name == "sockets" and socket.parent.name.startswith("sqlean-pg-")
            and (socket.stat().st_mode & 0o777) == 0o700, socket)
    with psycopg.connect(host=str(socket), port=5432, dbname="postgres", user="sqlean_test",
                          autocommit=True, prepare_threshold=None, connect_timeout=4) as other:
        other.execute("SET statement_timeout='5s'")
        pid, = other.execute("""SELECT pg_backend_pid() WHERE current_setting('data_directory')=%s
            AND current_setting('listen_addresses')='' AND inet_server_addr() IS NULL
            AND inet_client_addr() IS NULL AND current_database()='postgres'
            AND current_user=session_user AND current_user='sqlean_test'
            AND current_setting('track_activities')='on'""", (str(socket.parent / "data"),)).fetchone()
        require(pid == other.info.backend_pid and pid != db.info.backend_pid
                and other.info.server_version == 160015 and other.info.host == str(socket), (pid, socket))
        yield other
    gone(db, pid)


@contextmanager
def transaction(db):
    with db.transaction(force_rollback=True):
        db.execute("SET LOCAL client_min_messages='log'")
        db.execute("SET LOCAL statement_timeout='6s'")
        yield


def active(db, binary, source, index):
    """The live peer observes the exact query running, then disconnects itself."""
    with peer(db) as old:
        pid = old.info.backend_pid
        query = forms(binary, source, pid)[index]
        with transaction(db), ThreadPoolExecutor(max_workers=1) as runner:
            require(visible(db, pid) == 1, pid)
            active_seen = False
            backend = db.info.backend_pid
            running = runner.submit(observe, db, query)
            deadline = time.monotonic() + 4
            try:
                while time.monotonic() < deadline:
                    row = old.execute("SELECT state, query FROM pg_stat_activity WHERE pid=%s",
                                      (backend,)).fetchone()
                    if row == ("active", query):
                        active_seen = True
                        break
                    time.sleep(.005)
            finally:
                old.close()
            result = running.result(timeout=7)
            require(active_seen and 1 <= result["logged"] <= MAX and not visible(db, pid), result)
        gone(db, pid)
        with transaction(db):
            after = observe(db, query)
            require(after["logged"] == 0, after)
    return dict(form=LABELS[index], pid=pid, sqlSha256=digest(query), active=result, extinct=after)


def paired(args, db, path, source, initial, refresh=True):
    """Prime two independent snapshots while one private PID is still present."""
    with peer(db) as old, peer(db) as other, peer(db) as witness:
        pid = old.info.backend_pid
        pair = forms(args.binary, source, pid, initial, refresh)
        cli = check_cli(args, path, pair, pid, initial, refresh)
        if initial == MAX - 1:
            # Keep the peer live for both increments on both spellings.
            second = []
            for query in pair:
                with transaction(db):
                    require(visible(db, pid) == 1, pid)
                    second.append(observe(db, query, "22003"))
        # Both sessions remember the same live peer. The third session proves
        # the peer has gone before either spelling evaluates its first count.
        sessions = (db, other)
        native = []
        with transaction(db), transaction(other):
            require(all(visible(c, pid) == 1 for c in sessions), pid)
            old.close()
            gone(witness, pid)
            for c, query in zip(sessions, pair, strict=True):
                require(visible(c, pid) == 1, ("lost cached count", pid))
                expected = "22003" if initial == MAX else None
                if not refresh:
                    c.execute("SET LOCAL statement_timeout='250ms'")
                    expected = "57014"
                result = observe(c, query, expected)
                if expected is None:
                    require(result["logged"] == initial + 1 and not visible(c, pid), result)
                native.append(dict(cached=result, sqlSha256=digest(query)))
        gone(db, pid)
        for index, (query, row) in enumerate(zip(pair, native, strict=True)):
            with transaction(db):
                require(visible(db, pid) == 0, pid)
                result = observe(db, query)
                require(result["logged"] == initial, result)
                row["extinct"] = result
            if initial == MAX - 1:
                row["secondOverflow"] = second[index]
            if refresh and not args.baseline:
                for key in row.keys() - {"sqlSha256"}:
                    proof = cli[key]["backendPolling"]
                    require(row[key] == dict(logged=proof["logged"], sqlstate=proof["sqlstate"]), row)
    return dict(pid=pid, initial=initial, refresh=refresh, cli=cli,
                native=dict(zip(LABELS, native, strict=True)))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--local-bin", type=Path, required=True)
    parser.add_argument("--baseline", action="store_true")
    parser.add_argument("--report-json", type=Path)
    args = parser.parse_args()
    source = template()
    with TemporaryDirectory() as tmp, local_cluster(args.local_bin) as db:
        path = Path(tmp) / "schema.json"
        probes = [paired(args, db, path, source, n) for n in (0, MAX - 1, MAX)]
        probes.append(paired(args, db, path, source, 0, False))
        live = [active(db, args.binary, source, i) for i in range(2)]
        require(db.execute("""SELECT count(*) FROM pg_stat_activity
            WHERE backend_type='client backend' AND pid<>pg_backend_pid()""").fetchone() == (0,),
                "leaked polling peer")
        version = db.info.server_version
    report = dict(binarySha256=sha256(args.binary.read_bytes()).hexdigest(), baseline=args.baseline,
                  serverVersion=version, source=SOURCE, line=56, sourceFileSha256=FILE,
                  clientSha256=CLIENT, sqlSha256=TEMPLATE, normalizedSha256=dict(zip(LABELS, NORMALIZED)),
                  pairs=probes, live=live)
    if args.report_json:
        args.report_json.write_text(json.dumps(report, indent=2) + "\n")
    print(f"Polling verified on {len(probes)} pairs, {sum(len(p['cli']) for p in probes)} contexts, "
          f"{len(live)} live disconnections and "
          f"{sum(len(r)-1 for p in probes for r in p['native'].values()) + 2 * len(live)} native executions")


if __name__ == "__main__":
    main()
