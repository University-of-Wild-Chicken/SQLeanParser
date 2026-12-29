#!/usr/bin/env python3
"""Compare cluster lookup with PostgreSQL 16.15 on an isolated cluster."""

from check_domain_production_pairs_cli import typed
from check_postgresql_grammar_cli import require
from transition_replay import changed_inputs, execute, replay


INDICES = [70, 71, 72, 73, 74, 75, 76, 77, 78, 2064, 2065, 2067, 2068, 3045, 3046, 3047, 3048, 7259, 7260, 7261, 7262, 7264, 7266, 8718, 8719, 8720, 8721, 10178, 10179, 10180, 10181, 10182, 14530, 14531, 14532, 14533, 14534, 14535, 29175, 29176, 29177, 29178]
GENERATED = [17, 18, 86, 99, 103, 114, 140, 141, 142, 202, 214, 245, 355, 362, 363, 364, 668, 669, 670, 4456, 4457, 4458, 4509, 4510, 4511, 4728, 4741, 4751, 4757, 4765, 4766, 4767, 4768, 4769]
PINS = (
    "f7572ccf0159f4e4a31bfe1e00b4d18259563254967753e70076cfaaf4acfbee",
    "889c2f0386b6f57e0dfccdbc0cfed7c3fb1e06d7b8c81cdf32383651182efa36",
    "3956e3a4dc23fbb94579b7049cbd87454d4bfba0fe6d51f42e1ae75561ef963d",
    "8598f5b80405cebb53d7e0ceb5e3118cd2139bbffe0a1be1637735b0c52fbd27",
)


def changed():
    return changed_inputs(INDICES, {'3D000': [70, 71, 73, 74, 75, 76, 78, 8720, 8721, 29177, 29178], '42704': [72, 77, 2064, 2065, 2067, 2068, 10178, 10179, 10180, 10181, 10182], '42939': [7259], '58P01': [7260, 14534, 14535], '42P17': [7261, 7262, 7264, 7266], '55000': [14530]})


def previous(row):
    code = {'database-prerequisites': 'database.inventory', 'tablespace-prerequisites': 'tablespace.catalog', 'library-load-prerequisites': 'load.session'}[row["staticContract"]["kind"]]
    messages = {
        "database.inventory": "Supply consistent roleCatalog.settings.databaseInfo and schemaState",
        "tablespace.catalog": "Supply the cluster tablespace, filesystem-location clearance and role dependency inventories",
        "load.session": "Supply a backend library and file-resolution snapshot",
    }
    reason = dict(code=code, message=messages[code])
    return dict(assurance="declarative", diagnostic=reason, evidence="none", profile=row["profile"],
                staticContract=row["staticContract"], status="unsupported")


def observe(db, ast, query):
    import psycopg
    from psycopg import sql
    from check_initial_administration_cli import database
    from check_initial_database_transitions_cli import initial
    # A just-disconnected backend can still be leaving pg_stat_activity.
    import time
    for _ in range(200):
        if db.execute("SELECT count(*) FROM pg_stat_activity WHERE pid<>pg_backend_pid() "
                      "AND backend_type='client backend'").fetchone() == (0,):
            break
        time.sleep(0.01)
    initial(db)
    family, = ast
    # CREATE/DROP DATABASE and tablespace operations can require
    # top-level execution. Each spelling gets a separate backend.
    with psycopg.connect(db.info.dsn, autocommit=True, prepare_threshold=None) as client:
        try:
            client.execute(query)
        except psycopg.Error as exc:
            return dict(state=exc.sqlstate, effect=None)
        if family == "loadLibrary":
            library = ast[family]["filename"]
            require(library in ("plpgsql", "auto_explain", "passwordcheck"), library)
            effect = dict(library=dict(identity=library + ".so"))
        else:
            command = ast[family]["command"]
            name = command["name"]
            if family == "databaseDDL" and "create" in command["edit"]:
                effect = dict(database=database(client, name))
                client.execute(sql.SQL("DROP DATABASE {}").format(sql.Identifier(name)))
            else:
                require("drop" in command["edit"], command)
                if family == "databaseDDL":
                    require(not client.execute("SELECT 1 FROM pg_database WHERE datname=%s", (name,)).fetchall(), name)
                    effect = dict(absentDatabase=dict(name=name))
                else:
                    require(not client.execute("SELECT 1 FROM pg_tablespace WHERE spcname=%s", (name,)).fetchall(), name)
                    effect = dict(absentTablespace=dict(name=name))
        return dict(state="00000", effect=effect)


def inspect(row, native):
    cert = row["clusterLookup"]
    require((cert["sqlstate"] or "00000") == native["state"] and cert["effect"] == native["effect"],
            (cert, native))
    if cert["effect"]:
        unchanged = any(k in cert["effect"] for k in ("absentDatabase", "absentTablespace"))
        require(row.get("catalogUnchanged", False) == unchanged, row)


def restore(row, state=None):
    """Compare the standalone decision before replaying the open obligations."""
    if "clusterLookup" not in row:
        require(state is None, row)
        return row
    cert = row["clusterLookup"]
    code = cert["sqlstate"]
    if state is not None:
        require((code or "00000") == state, (state, row))
    require(row["externalConditions"] and (cert["effect"] is None) == bool(code), row)
    if code:
        require(row["status"] in ("invalid", "rejected") and
                row["diagnostic"]["code"] == "postgresql." + code, row)
    else:
        require(row["status"] in ("valid", "checked") and row["outputColumns"] == [], row)
    return previous(row)


def controls(args, db, path):
    # A user-supplied role catalog or an extra schema key must not imply
    # the bootstrap database inventory or a specific filesystem.
    docs = typed(args.binary, path, ["DROP DATABASE absent", "LOAD 'auto_explain'",
                                    "DROP TABLESPACE absent"], dict(tables=[], unrelated=[]))
    for item in docs:
        require("clusterLookup" not in item["static"] and item["static"]["status"] == "unsupported", item)


if __name__ == "__main__":
    replay(__doc__, INDICES, GENERATED, PINS, previous, changed(), observe, inspect, controls)
