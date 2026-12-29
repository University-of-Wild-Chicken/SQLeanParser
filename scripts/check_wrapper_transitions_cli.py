#!/usr/bin/env python3
"""Check handler and validator binding and ordered FDW options against PostgreSQL 16.15."""

from check_definition_prerequisites_cli import paired
from check_postgresql_grammar_cli import require
from transition_replay import changed_inputs, execute, replay


INDICES = [
    153, 154, 155, 156, 158, 159, 160, 161, 162, 163, 164, 165, 166, 167, 168, 169, 170, 175, 176, 179,
    180, 3182, 3183, 3184, 3185, 3186, 3187, 3188, 3189, 3190, 3191, 3193, 3194, 3195, 3196, 3197, 3198,
    3200, 3201, 3202, 26260, 26261,
]
GENERATED = [
    24, 62, 164, 2227, 2228, 2229, 2231, 2233, 2237, 2238, 2240,
]
ERRORS = {
    "42704": [163, 164, 165],
    "42883": [156, 158, 175, 3193, 3198, 3200],
    "HV00D": [154, 155, 179],
    "HV00J": [153],
}
PAIRS = "0a0509661d0dfcb654962d65c10c701bf9373d7853731ca154061fd6e7849ca2"
TREES = "e856294a06a14017a8d89ff751c97ab905f82a38a6e14f40426e0feea14d3cfc"
PRIOR = "ced11583367ac169639112bf9793a0dc80759e38786e9f8ff2e1813c3d261861"
NATIVE = "859892002b14859f942915d9c2f336dd7c9e9148b57a1af66d57f5ef8af92812"


def previous(row):
    reason = dict(code="foreign.catalog", message="Provide the foreign catalog and the actor's effective privileges")
    return dict(assurance="declarative", diagnostic=reason, evidence="none", profile=row["profile"],
                staticContract=row["staticContract"], status="unsupported")


def changed():
    return changed_inputs(INDICES, ERRORS)


def wrappers(db):
    from check_foreign_production_pairs_cli import foreign
    inventory = foreign(db)
    require(not inventory["servers"] and not inventory["mappings"], inventory)
    return inventory["wrappers"]


def observe(db, ast, query):
    from psycopg import sql
    cmd = ast["foreignDDL"]["command"]["wrapper"]
    name = cmd["name"]
    package = {"file_fdw":"file_fdw", "postgres_fdw":"postgres_fdw", "dblink_fdw":"dblink"}.get(name)
    if cmd["create"]:
        package = "file_fdw" if any(f["function"] == ["file_fdw_handler"] for f in cmd["functions"]) else None
    with db.transaction(force_rollback=True):
        if not cmd["create"]:
            require(execute(db, query) == "42704", ("absent wrapper", query))
        if package:
            db.execute(sql.SQL("CREATE EXTENSION {}").format(sql.Identifier(package)))
        elif not cmd["create"]:
            db.execute(sql.SQL("CREATE FOREIGN DATA WRAPPER {}").format(sql.Identifier(name)))
        before = wrappers(db)
        state = execute(db, query)
        return dict(extension=package, before=before, after=wrappers(db), state=state)


def inspect(row, native):
    action = row["wrapperTransition"]
    require(action["extension"] == native["extension"] and (action["sqlstate"] or "00000") == native["state"],
            (action, native))
    for phase in ("before", "after"):
        require(sorted(action[phase], key=lambda r: r["name"]) == native[phase], (action, native))


def controls(args, db, path):
    with db.transaction(force_rollback=True):
        db.execute("CREATE FOREIGN DATA WRAPPER w OPTIONS (a '1', b '2')")
        require(execute(db, "ALTER FOREIGN DATA WRAPPER w OPTIONS (SET a '3', DROP b)") == "00000",
                "existing options")
        require(wrappers(db)[0]["options"] == [["a", "3"]], "ordered option edits")
    if args.baseline:
        return
    texts = ["ALTER FOREIGN DATA WRAPPER w OPTIONS (ADD a '1', SET a '2', ADD b '3', DROP b)",
             "ALTER FOREIGN DATA WRAPPER w OPTIONS (SET a '3')",
             "CREATE FOREIGN DATA WRAPPER w HANDLER pg_catalog.postgresql_fdw_validator",
             "CREATE FOREIGN DATA WRAPPER w VALIDATOR pg_catalog.postgresql_fdw_validator"]
    _, rows = paired(args.binary, path, dict(tables=[]), texts)
    require([r["wrapperTransition"]["sqlstate"] for r in rows] == [None, "42704", "42883", None], rows)
    for q, row in zip(texts, rows, strict=True):
        with db.transaction(force_rollback=True):
            if q.startswith("ALTER"):
                db.execute("CREATE FOREIGN DATA WRAPPER w")
            before = wrappers(db)
            state = execute(db, q)
            inspect(row, dict(extension=None, before=before, state=state, after=wrappers(db)))
    _, richer = paired(args.binary, path, dict(tables=[], foreignState={}), texts)
    require(all("wrapperTransition" not in r for r in richer), richer)


if __name__ == "__main__":
    replay(__doc__, INDICES, GENERATED, (PAIRS, TREES, PRIOR, NATIVE), previous, changed(), observe, inspect, controls)
