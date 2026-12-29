#!/usr/bin/env python3
"""Check database transitions only in temporary, isolated PG16.15 clusters.

The source and canonical spellings are pinned before the postmaster starts.
CREATE DATABASE is top-level only. Each fresh clone is removed immediately.
DROP and MOVE controls against the connected database stop before mutation.
The remaining ALTER commands execute in transactions that always roll back.
"""

import argparse
from contextlib import contextmanager, nullcontext
from collections import Counter
import json
import os
from pathlib import Path
import re
from tempfile import TemporaryDirectory
from unittest.mock import patch

from check_assurance_cli import EXE
from check_initial_administration_cli import database, check_tablespaces, PROFILE
from check_initial_definitions_cli import typed
from check_polymorphic_source_calls import digest, encoded
from check_postgresql_cli import connection
from check_postgresql_grammar_cli import require
from check_sql_polymorphic_families_cli import assurance


CASES = [
    ('CREATE DATABASE d_new CONNECTION LIMIT 6 ALLOW_CONNECTIONS TRUE', '00000'),
    ('ALTER DATABASE d_renamed CONNECTION LIMIT 2 ALLOW_CONNECTIONS FALSE', '3D000'),
    ('CREATE DATABASE d_child TEMPLATE d_renamed OWNER d_owner', '42704'),
    ('ALTER DATABASE d_child CONNECTION LIMIT -2', '22023'),
    ('ALTER DATABASE d_child CONNECTION LIMIT 1 CONNECTION LIMIT 2', '42601'),
    ('CREATE DATABASE d_denied OWNER d_plain', '42704'),
    ('CREATE DATABASE d_denied TEMPLATE postgres', '00000'),
    ('CREATE DATABASE d_denied TEMPLATE missing', '3D000'),
    ('ALTER DATABASE postgres RENAME TO d_active', '0A000'),
    ('ALTER DATABASE postgres ALLOW_CONNECTIONS FALSE', '22023'),
    ('DROP DATABASE postgres', '55006'),
    ('CREATE DATABASE d_source OWNER d_owner', '42704'),
    ('ALTER DATABASE postgres SET TABLESPACE missing', '55006'),
    ("CREATE DATABASE d_local ENCODING 'LATIN1'", '22023'),
    ('ALTER DATABASE postgres IS_TEMPLATE true', '00000'),
    ('CREATE DATABASE owned_database OWNER old_owner', '42704'),
    ('ALTER DATABASE postgres CONNECTION LIMIT 20', '00000'),
    ('ALTER DATABASE postgres SET enable_seqscan TO OFF', '00000'),
    ('ALTER DATABASE postgres OWNER TO root', '42704'),
    ('CREATE DATABASE ts_db TABLESPACE ts_main', '42704'),
    ('CREATE DATABASE fresh ALLOW_CONNECTIONS FALSE CONNECTION LIMIT 3', '00000'),
    ('CREATE DATABASE fresh TEMPLATE postgres OWNER sqlean_test', '00000'),
    ('CREATE DATABASE fresh OWNER absent_user TEMPLATE absent_source', '42704'),
    ('CREATE DATABASE fresh TEMPLATE never_a_database', '3D000'),
    ('CREATE DATABASE fresh TABLESPACE no_space', '42704'),
    ("CREATE DATABASE fresh ENCODING 'LATIN9'", '22023'),
    ("CREATE DATABASE fresh ENCODING 'WIN1252'", '22023'),
    ('ALTER DATABASE absent CONNECTION LIMIT -3', '22023'),
    ('ALTER DATABASE absent IS_TEMPLATE FALSE IS_TEMPLATE TRUE', '42601'),
    ('ALTER DATABASE absent IS_TEMPLATE TRUE ALLOW_CONNECTIONS FALSE', '3D000'),
    ('ALTER DATABASE postgres RENAME TO alternate', '0A000'),
    ('ALTER DATABASE postgres SET TABLESPACE pg_default', '55006'),
    ('ALTER DATABASE postgres OWNER TO no_such_local_owner', '42704'),
    ('ALTER DATABASE postgres CONNECTION LIMIT 1 ALLOW_CONNECTIONS TRUE', '00000'),
    ('ALTER DATABASE postgres CONNECTION LIMIT -7', '22023'),
    ('ALTER DATABASE postgres CONNECTION LIMIT 3 CONNECTION LIMIT 4', '42601'),
    ('ALTER DATABASE postgres IS_TEMPLATE FALSE ALLOW_CONNECTIONS FALSE', '22023'),
    ('ALTER DATABASE postgres SET enable_hashjoin TO OFF', '00000'),
    ("ALTER DATABASE postgres SET enable_indexscan TO 'yes'", '00000'),
]
OPTION_CASES = [
    "CREATE DATABASE fresh TEMPLATE template0 ENCODING 'LATIN1'",
    'CREATE DATABASE fresh TABLESPACE pg_default',
    'ALTER DATABASE postgres OWNER TO sqlean_test',
    'ALTER DATABASE template1 IS_TEMPLATE TRUE',
    'ALTER DATABASE postgres SET application_name TO demo',
    'ALTER DATABASE postgres REFRESH COLLATION VERSION',
]
REVIEWED = "a62718c3953e577d1b5d97523afb2ff1facf67cbd3bf7bfb06d02ba5119288fa"
NATIVE = "7319071a588b7eadfc2f2e37f411e6e6c39cf0130c4c1cfada79b0ad1edcca27"


@contextmanager
def local_cluster(bins):
    """Only the postmaster launched here can receive these commands."""
    import psycopg
    require(bins and Path(bins).is_dir(), "local PostgreSQL binaries required")
    clean = {k: v for k, v in os.environ.items() if not k.startswith("PG")}
    with patch.dict(os.environ, clean, clear=True), connection(argparse.Namespace(local_bin=bins), utc=True) as pg:
        socket = Path(pg[pg.index("-h")+1]).resolve()
        require(socket.is_absolute() and socket.name == "sockets" and
                socket.parent.name.startswith("sqlean-pg-") and socket.is_dir() and
                (socket.stat().st_mode & 0o777) == 0o700, "not an isolated socket")
        with psycopg.connect(host=str(socket), port=5432, dbname="postgres", user="sqlean_test",
                             autocommit=True, prepare_threshold=None) as conn:
            expected = str(socket.parent / "data")
            require(conn.info.host == str(socket) and conn.info.server_version == 160015 and
                    conn.execute("""SELECT current_setting('data_directory')=%s
                        AND current_setting('listen_addresses')='' AND inet_server_addr() IS NULL
                        AND inet_client_addr() IS NULL AND current_database()='postgres'
                        AND current_user=session_user AND current_user='sqlean_test'
                        AND current_setting('is_superuser')='on'""", (expected,)).fetchone() == (True,),
                    "wrong database, instance or socket")
            conn.execute("SET statement_timeout='8s'")
            yield conn


def initial(conn):
    check_tablespaces(conn)
    require(conn.execute("""
        SELECT current_database()='postgres' AND current_user='sqlean_test'
          AND array_agg(datname::text ORDER BY datname)=ARRAY['postgres','template0','template1']
          AND bool_and(datdba=10 AND datistemplate=(datname<>'postgres') AND
                       datallowconn=(datname<>'template0') AND datconnlimit=-1 AND
                       pg_encoding_to_char(encoding)='UTF8' AND datlocprovider='c' AND
                       datcollate='C' AND datctype='C' AND dattablespace=1663)
          AND NOT EXISTS (TABLE pg_prepared_xacts) AND NOT EXISTS (TABLE pg_db_role_setting)
          AND NOT EXISTS (SELECT FROM pg_stat_activity WHERE pid<>pg_backend_pid()
                           AND (datname IS NOT NULL OR backend_type='client backend'))
          AND NOT EXISTS (SELECT FROM pg_roles WHERE rolname<>'sqlean_test' AND rolname !~ '^pg_')
        FROM pg_database""").fetchone() == (True,), "database inventory or other backend")


def observe(conn, text):
    import psycopg
    initial(conn)
    require(";" not in text.rstrip().removesuffix(";"), "multiple commands")
    # ALTER DATABASE ... SET TABLESPACE is a top-level-only statement,
    # as are CREATE and DROP. Other changes to postgres are rolled back.
    create = re.fullmatch(r'CREATE DATABASE "?([a-z_]+)"? .*', text)
    standalone = bool(create or text.startswith("DROP DATABASE") or " SET TABLESPACE " in text)
    if text.startswith("DROP"):
        require(re.fullmatch(r'DROP DATABASE (?:postgres|"postgres");?', text), "unexpected DROP")
    if " SET TABLESPACE " in text:
        require(re.match(r'ALTER DATABASE (?:postgres|"postgres") SET TABLESPACE ', text), "unexpected target")
    with nullcontext() if standalone else conn.transaction(force_rollback=True):
        try:
            conn.execute(text, prepare=False)
        except psycopg.Error as exc:
            return exc.sqlstate, exc.diag.source_function, None
        if create:
            target = create[1]
            require(target not in ("template0", "template1", "postgres"), "refusing to touch a stock database")
            row = database(conn, target)
            require(not row["template"], "unexpected template")
            conn.execute(psycopg.sql.SQL("DROP DATABASE {}").format(psycopg.sql.Identifier(target)), prepare=False)
            return "00000", None, {"database":row}
        require(not standalone, "unexpected top-level success")
        if " SET " in text or " RESET " in text:
            raw = conn.execute("""
                SELECT unnest(setconfig) FROM pg_db_role_setting s JOIN pg_database d ON d.oid=s.setdatabase
                WHERE d.datname='postgres' AND setrole=0
                """).fetchall()
            return "00000", None, {"databaseSettings": {"name":"postgres",
                                                        "entries":[v.split("=", 1) for v, in raw]}}
        return "00000", None, {"database":database(conn, "postgres")}


def reviewed(binary):
    pairs = [(q, typed(binary, q)[1], code) for q, code in CASES]
    require(len(pairs) == len(set(pairs)) == 39 and digest(encoded(pairs)) == REVIEWED,
            "changed database command, spelling or SQLSTATE")
    return pairs


def replay(bins, pairs):
    require(digest(encoded(pairs)) == REVIEWED, "unreviewed database transition")
    records = []
    with local_cluster(bins) as conn:
        for sql, canonical, code in pairs:
            first, second = [observe(conn, form) for form in (sql, canonical)]
            require(first == second and first[0] == code, (sql, first, second))
            records.append(first)
        initial(conn)
    require(digest(encoded(records)) == NATIVE, "changed database rows or first error")
    return records


def check(result, observation, executable=False):
    code, _, effect = observation
    valid = code == "00000"
    status = ("checked" if executable else "valid") if valid else ("rejected" if executable else "invalid")
    require(result["profile"] == PROFILE and result["status"] == status, (code, result))
    if valid:
        require(result["evidence"] == ("checker-acceptance" if executable else "declarative-derivation")
                and result["initialAdministration"] == effect and result["outputColumns"] == [],
                (result, effect))
    else:
        require(result["diagnostic"]["code"] == "postgresql." + code and "initialAdministration" not in result,
                (code, result))


def main():
    from check_supplied_catalog_checks_cli import FLAGS, check as check_flags
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--local-bin", type=Path, required=True)
    parser.add_argument("--report-json", type=Path)
    args = parser.parse_args()
    inputs = [args.binary, args.local_bin / "postgres"]
    hashes = [digest(p.read_bytes()) for p in inputs]
    pairs = reviewed(args.binary)
    records = replay(args.local_bin, pairs)
    with TemporaryDirectory() as tmp:
        empty = Path(tmp) / "empty.json"
        empty.write_text('{"tables":[]}')
        for (query, canonical, _), record in zip(pairs, records, strict=True):
            for form in (query, canonical):
                result, stable = typed(args.binary, form)
                require(stable == canonical, ("rendering", form))
                check(result, record)
                for tier in ("contract", "checked"):
                    check(assurance(args.binary, form, tier), record, tier == "checked")
                supplied = typed(args.binary, form, empty)[0]
                if query in dict(FLAGS):
                    check_flags(supplied, dict(FLAGS)[query])
                else:
                    from check_cluster_lookup_cli import restore
                    prior = restore(supplied, record[0])
                    require(prior["status"] == "unsupported" and
                            supplied["clusterLookup"]["effect"] == record[2], (form, supplied, record))
        # check_initial_database_options_cli.py pins the native effects
        # for this additional group and the supplied-context boundary.
        for query in OPTION_CASES:
            result, canonical = typed(args.binary, query)
            for row in (result, typed(args.binary, canonical)[0]):
                require(row["profile"] == PROFILE and row["status"] == "valid", (query, row))
            compact = typed(args.binary, query, empty)[0]
            require(compact["status"] == "valid" and compact["externalConditions"] and
                    compact["clusterLookup"]["effect"] == result["initialAdministration"], query)
    counts = dict(Counter(code for code, _, _ in records))
    require([digest(p.read_bytes()) for p in inputs] == hashes, "changed binary during replay")
    if args.report_json:
        require(args.report_json.resolve() not in {p.resolve() for p in inputs}, "refusing to overwrite inputs")
        report = {"binarySha256": hashes[0], "postgresSha256": hashes[1], "serverVersion": 160015,
                  "counts": counts, "pairs": pairs, "observations": records,
                  "reviewedSha256": REVIEWED, "nativeSha256": NATIVE}
        args.report_json.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    print(f"Passed {len(records)} paired PG16.15 database commands and {len(OPTION_CASES)} option controls {counts}")


if __name__ == "__main__":
    main()
