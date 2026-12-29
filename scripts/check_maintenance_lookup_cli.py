#!/usr/bin/env python3
"""Statistics, tablespace and collation name resolution on a stock PostgreSQL 16.15 server."""
from check_domain_production_pairs_cli import typed
from check_postgresql_grammar_cli import require
from check_select_dependencies_cli import EMPTY
from transition_replay import changed_inputs, replay

INDICES = [50, 51, 338, 430, 872, 874, 875, 970]
GENERATED = [16, 43, 229, 230, 233, 234, 241, 242, 261, 696, 697, 698, 704, 705, 706, 719, 720, 721, 1984, 1985, 1986, 1987, 1988, 1989, 4770]
PINS = (
    "fb1e56a2639a7c97407f5fd836aa6e366736799802405de6047fb25133594437",
    "ba30b54f8f04fd437554f3a50587e8cb97805b2279e656b3b29fb57cfbcd6918",
    "e988be31164cf1bc5f3e78adf5dba038ff1fceb38533e8abd9b384c252214865",
    "37bfe999a5cfad084d8c9290b09c1971f5e44bd5219220c67d2d193347aa9bc3",
)
ERRORS = {"42704": [338, 430, 874, 875, 970]}


def changed():
    return changed_inputs(INDICES, ERRORS)


def previous(row):
    if "maintenanceLookup" not in row:
        return row
    return dict(assurance=row["assurance"], diagnostic=row["maintenanceLookup"]["priorDiagnostic"],
                evidence="none", profile=row["profile"], staticContract=row["staticContract"], status="unsupported")


def version(db, name):
    data = db.execute("""SELECT collprovider, collencoding, collversion, pg_collation_actual_version(oid)
        FROM pg_collation WHERE collnamespace='pg_catalog'::regnamespace AND collencoding IN (-1,6)
        AND collname=%s""", (name,)).fetchall()
    if not data:
        return None
    row, = data
    return list(row)


def observe(db, ast, query):
    import psycopg
    kind = {"refreshCollation": "collation", "statistics": "statistics",
            "relationAlteration": "tablespace"}[next(iter(ast))]
    result = dict(kind=kind)
    if kind == "collation":
        name = ast["refreshCollation"]["target"]["name"]
        result.update(name=name, before=version(db, name))
    elif kind == "statistics":
        require(db.execute("SELECT count(*) FROM pg_statistic_ext").fetchone() == (0,), query)
    else:
        require(db.execute("SELECT spcname FROM pg_tablespace ORDER BY 1").fetchall()
                == [("pg_default",), ("pg_global",)], query)
    notices = []

    def notice(diag):
        notices.append(diag.sqlstate)

    db.add_notice_handler(notice)
    try:
        with db.transaction(force_rollback=True):
            db.execute(query)
            result["state"] = "00000"
            if kind == "collation":
                after = version(db, name)
                require(after and after == result["before"] and after[2] == after[3], (query, after))
                result["after"] = after
            else:
                require(kind == "statistics" and ast["statistics"]["command"]["alter"]["ifExists"]
                        and db.execute("SELECT count(*) FROM pg_statistic_ext").fetchone() == (0,)
                        and notices, query)
    except psycopg.Error as error:
        result["state"] = error.sqlstate
    finally:
        db.remove_notice_handler(notice)
    result["notices"] = notices
    return result


def inspect(row, native):
    info = row["maintenanceLookup"]
    require(info["kind"] == native["kind"] and (info["sqlstate"] or "00000") == native["state"], row)
    if info["kind"] == "statistics":
        require(info["skipped"] == (native["state"] == "00000") == row.get("catalogUnchanged", False), row)
    if "after" in native:
        require(info["name"] == native["name"] and info["stored"] == native["after"][2], (native, info))


def controls(args, db, path):
    if args.baseline:
        return
    for q, state in [("ALTER STATISTICS IF EXISTS missing SET STATISTICS -2", "22023"),
                     ("ALTER TABLE ALL IN TABLESPACE nowhere SET TABLESPACE pg_default", "42704")]:
        doc, = typed(args.binary, path, [q], EMPTY)
        require(observe(db, doc["ast"], q)["state"] == state
                and doc["static"]["diagnostic"]["code"] == "postgresql." + state, doc["static"])
        supplied, = typed(args.binary, path, [q], dict(EMPTY, rawModeVariables=["x"]))
        require("maintenanceLookup" not in supplied["static"], supplied)


if __name__ == "__main__":
    replay(__doc__, INDICES, GENERATED, PINS, previous, changed(), observe, inspect, controls)
