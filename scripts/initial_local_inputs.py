"""Two isolated, top-level PostgreSQL 16.15 prerequisite failures."""
import argparse
import json
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

from check_postgresql_cli import connection
from check_postgresql_grammar_cli import require

PROFILE = "sqlean-pg16-standalone-inputs-v0.1"
# No caller-provided command can enter the autocommit probes below.
PAIRS = {
    "CreateSubscriptionStmt": (
        "CREATE SUBSCRIPTION regress_testsub5 CONNECTION 'port=-1' PUBLICATION testpub;",
        """CREATE SUBSCRIPTION "regress_testsub5" CONNECTION 'port=-1' PUBLICATION "testpub";""",
        "08006", "invalid port number"),
    "CreateTableSpaceStmt": (
        "CREATE TABLESPACE regress_badspace LOCATION '/no/such/location';",
        """CREATE TABLESPACE "regress_badspace" LOCATION '/no/such/location';""",
        "58P01", "does not exist"),
}


def approved(row):
    kind = row["nativeNodeOrState"]
    require(kind in PAIRS and row["emptyCatalogContract"]["profile"] == PROFILE,
            "not a standalone prerequisite")
    source, canonical, code, reason = PAIRS[kind]
    require((row["sql"], row["canonical"]) == (source, canonical) and
            row["emptyCatalogContract"]["status"] == "invalid" and
            row["emptyCatalogContract"]["code"] == "postgresql." + code, "unreviewed standalone input")
    return {"sqlstate": code, "reason": reason}


def validate(row, receipt):
    expected = approved(row)
    require(receipt.get("standalone") == [expected, expected], "standalone errors do not agree")


def replay(pg, row):
    expected = approved(row)
    # Use a separate process and postmaster so there is no inherited
    # service, host address or connection setting. Only an empty local
    # Unix socket directory is available for the invalid port.
    env = {k: v for k, v in os.environ.items() if not k.startswith("PG")}
    with TemporaryDirectory(prefix="sqlean-offline-") as directory:
        env.update(PGHOST=directory, PGCONNECT_TIMEOUT="2", LC_ALL="C")
        result = subprocess.run([sys.executable, "-B", str(Path(__file__).resolve()),
                                 str(Path(pg[0]).resolve().parent), row["nativeNodeOrState"]],
                                text=True, capture_output=True, env=env, timeout=45)
    require(result.returncode == 0, result.stderr)
    observed = json.loads(result.stdout)
    require(observed == [expected, expected], (expected, observed))
    return observed


def native(args):
    import psycopg
    from psycopg.conninfo import conninfo_to_dict
    source, canonical, code, reason = PAIRS[args.kind]
    directory = Path(os.environ["PGHOST"])
    require(directory.is_absolute() and directory.name.startswith("sqlean-offline-") and
            not any(directory.iterdir()) and not ({"PGHOSTADDR", "PGSERVICE"} & set(os.environ)),
            "expected a dedicated empty socket directory")
    results = []
    with connection(args, utc=True) as pg, psycopg.connect(
            host=pg[pg.index("-h")+1], user="sqlean_test", dbname="postgres", autocommit=True) as conn:
        require(conn.info.server_version == 160015 and conn.execute("SHOW listen_addresses").fetchone() == ("",),
                "wrong PostgreSQL cluster")
        require(conn.autocommit and conn.execute("""
            SELECT current_user = 'sqlean_test' AND current_database() = 'postgres'
                AND current_setting('is_superuser') = 'on'
                AND NOT pg_is_in_recovery()
                AND current_setting('transaction_read_only') = 'off'
                AND current_setting('allow_in_place_tablespaces') = 'off'
                AND current_setting('max_replication_slots')::int > 0
                AND NOT EXISTS (SELECT FROM pg_event_trigger)
                AND NOT EXISTS (SELECT FROM pg_replication_slots)
                AND NOT EXISTS (SELECT FROM pg_subscription)
                AND NOT EXISTS (SELECT FROM pg_replication_origin)
                AND (SELECT array_agg(spcname::text ORDER BY spcname) FROM pg_tablespace)
                    = ARRAY['pg_default', 'pg_global']
        """).fetchone() == (True,), "standalone DDL prerequisites do not hold")
        for text in (source, canonical):
            subscription = args.kind == "CreateSubscriptionStmt"
            if subscription:
                require(conninfo_to_dict(text.split("'")[1]) == {"port": "-1"}, "unexpected connection option")
            else:
                require(os.access("/", os.X_OK) and not os.access("/", os.W_OK) and not os.path.lexists("/no") and
                        conn.execute("SELECT pg_stat_file('/no',true) IS NULL").fetchone() == (True,),
                        "missing-directory premise does not hold")
            try:
                conn.execute(text, prepare=True)
            except psycopg.Error as error:
                expected = ('could not connect to the publisher: invalid port number: "-1"' if subscription
                            else 'directory "/no/such/location" does not exist')
                require(error.sqlstate == code and error.diag.message_primary == expected and reason in expected,
                        (text, error))
                results.append({"sqlstate": error.sqlstate, "reason": reason})
            else:
                raise AssertionError("unexpected success")
            require(not any(directory.iterdir()) and (subscription or not os.path.lexists("/no")) and
                    conn.execute("SELECT (SELECT count(*) FROM pg_subscription),"
                                 "(SELECT count(*) FROM pg_replication_origin),"
                                 "(SELECT count(*) FROM pg_tablespace)").fetchone() == (0, 0, 2),
                    "standalone rejection changed server state")
    return results


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("local_bin", type=Path)
    parser.add_argument("kind", choices=list(PAIRS))
    print(json.dumps(native(parser.parse_args())))
