#!/usr/bin/env python3
"""Verify foreign server lookup against an isolated PostgreSQL 16.15 instance."""

from check_domain_production_pairs_cli import typed
from check_postgresql_grammar_cli import require
from transition_replay import changed_inputs, execute, replay


INDICES = [3219, 3221, 3222, 3235, 3236, 3240, 3244, 3245, 3274, 11664, 11665, 11666, 11667, 11668, 11669, 11670, 11671, 11672, 11673, 11674, 11675, 11676, 11677, 26266, 26267, 26270, 26271, 26272, 26273]
GENERATED = [109, 295, 2271, 2286, 2287, 2288, 2289]
PINS = (
    "c41c2e89c61e89ccce80329dda7d0ab152aa583ffb1de9119b7e4744e2fc1f96",
    "5af40e2fcb12b38851835ae8e413cef237d6f0b866d06f740527d38f9b685356",
    "509d027df7229aecf0cfc608cc116185828713e68883d8403fa6e22115e627e6",
    "0df7bb9826bd8b48e9a6b32d6107bf5632784fabe7a75c8c032b708278cba24c",
)


def changed():
    return changed_inputs(INDICES, {'42704': INDICES})


def previous(row):
    reason = dict(code="foreign_table.catalog",
                  message="Supply registered foreign objects, local type and namespace inventory, and the effective remote catalog")
    return dict(assurance="declarative", diagnostic=reason, evidence="none", profile=row["profile"],
                staticContract=row["staticContract"], status="unsupported")


def observe(db, ast, query):
    import psycopg
    require(db.execute("SELECT srvname FROM pg_foreign_server").fetchall() == [], "foreign server registered")
    with db.transaction(force_rollback=True):
        try:
            with db.transaction():
                db.execute(query)
        except psycopg.Error as err:
            require(err.sqlstate == "42704", (query, err))
            return dict(state=err.sqlstate, importSchema="importSchema" in ast["foreignTable"]["command"],
                        emptyServerInventory=True)
        raise AssertionError(query)


def inspect(row, native):
    cert = row["foreignServerLookup"]
    request = row["staticContract"]
    require(cert == dict(server=request["server"], servers=[], remoteAccess=False,
                         remoteSchema=request.get("remote"), sqlstate=native["state"]) and
            (request["action"] == "import") == native["importSchema"] and native["emptyServerInventory"], cert)


def restore(row, is_import):
    """Check a compact lookup before comparing its earlier open prerequisites."""
    request = row["staticContract"]
    require(row["status"] == "invalid" and row["diagnostic"]["code"] == "postgresql.42704"
            and row["externalConditions"] and row["profile"] == "sqlean-pg16-foreign-tables-v0.1"
            and request["resolution"] == "lookup" and request["status"] == "unsupported"
            and request["action"] == ("import" if is_import else "create")
            and not any(k.startswith("output") for k in row), row)
    inspect(row, dict(state="42704", importSchema=is_import, emptyServerInventory=True))
    return previous(row)


def controls(args, db, path):
    sql = "CREATE FOREIGN TABLE IF NOT EXISTS occupied (x int) SERVER absent"
    with db.transaction(force_rollback=True):
        db.execute("CREATE TABLE occupied (x int)")
        require(execute(db, sql) == "00000", "guarded collision")
    richer = dict(tables=[dict(name="occupied", columns=[dict(name="x", type="INTEGER", nullable=True)])])
    row, = typed(args.binary, path, [sql], richer)
    require("foreignServerLookup" not in row["static"] and row["static"]["status"] == "unsupported", row)


if __name__ == "__main__":
    replay(__doc__, INDICES, GENERATED, PINS, previous, changed(), observe, inspect, controls)
