#!/usr/bin/env python3
"""Compare reviewed grammar pairs for absent namespaces and stock integer casts."""
import argparse
from collections import Counter
from contextlib import nullcontext
import hashlib
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from check_assurance_cli import EXE
from check_initial_administration_cli import PROFILE, check_initial
from check_initial_definitions_cli import typed
from check_postgresql_cli import connection
from check_postgresql_grammar_cli import require
from check_postgresql_production_pairs_cli import probes

# Both SQL spellings are pinned before either reaches the backend.
REVIEWED = [
    ({17, 140, 202, 4457, 4458, *range(4729, 4765)} - {4751, 4757},
     "a8af47a66b65281fe4adf5e9e4296e6b43728b08df437a245943c3d63d9952b3"),
    ({214, 355, 4510, 4511, *range(2144, 2148)},
     "0810e1fde0338b123fd96f26930c6c8084605a5c9692bd0093e6b5e48c77477b"),
    ({58, 93, 292, *range(4155, 4192)},
     "ccb922cb510bf32ba06a4b7c99e14b39ef2b486ca8a8e1e1677b7beb6c27e270"),
]
CASTS = """SELECT castsource, casttarget, castfunc, castcontext, castmethod,
    (SELECT count(*) FROM pg_depend WHERE classid='pg_cast'::regclass AND objid=c.oid)
    FROM pg_catalog.pg_cast c WHERE castsource IN (23,1007) AND casttarget IN (23,1007)"""


def casts(db):
    result = []
    for src, dst, fn, context, method, deps in db.execute(CASTS).fetchall():
        require(not fn and not deps and method == "i", ("unexpected dependencies", src, dst))
        result.append(dict(source=src, target=dst, function=None, context=context, method=method,
                           dependencies=[], pinned=False, extension=False, dependents=False))
    return result


def inventory(db):
    check_initial(db)
    require(not casts(db), "unexpected stock cast")
    data = db.execute("""SELECT t.oid, nspname, typname, typtype, typisdefined, typarray, typlen, typbyval,
                        typalign, pg_has_role(typowner,'USAGE'), has_type_privilege(t.oid,'USAGE')
                        FROM pg_type t JOIN pg_namespace n ON n.oid=t.typnamespace
                        WHERE t.oid IN (23,1007) ORDER BY t.oid""").fetchall()
    require(data == [(23, "pg_catalog", "int4", "b", True, 1007, 4, True, "i", True, True),
                     (1007, "pg_catalog", "_int4", "b", True, 0, -1, False, "i", True, True)], data)
    for relation, field in (("pg_database", "datname"), ("pg_tablespace", "spcname"), ("pg_roles", "rolname")):
        require(not db.execute(f"SELECT FROM {relation} WHERE {field} IN ('witness_1','extra_space','absent_owner')"
                               ).fetchall(), relation)


def check(db, binary, sql, rendered, path):
    import psycopg
    model, canonical = typed(binary, sql)
    require(model["profile"] == PROFILE and canonical == rendered, (sql, model))
    explicit = typed(binary, sql, path)[0]
    is_cast = "CAST" in sql.split()[:2]
    require(explicit["profile"] != PROFILE, (sql, explicit))
    if is_cast:
        contract = explicit["staticContract"]
        create = sql.startswith("CREATE")
        array = "ARRAY" in sql.upper() or "[" in sql
        code = "conversion.catalog"
        if create and not array:
            code = "conversion.self_cast"
        elif create and "WITHOUT FUNCTION" in sql.upper():
            code = "conversion.binary_array"
        pending = code == "conversion.catalog"
        if pending:
            from check_conversion_transitions_cli import previous
            action = explicit["conversionTransition"]
            expected = None if create or "IF EXISTS" in sql else "42704"
            require(action["sqlstate"] == expected and explicit["externalConditions"] and
                    explicit["status"] == ("invalid" if expected else "valid"), explicit)
            if expected is None:
                require(action["after"]["casts"] == model["initialAdministration"]["integerCasts"]["casts"],
                        (sql, explicit, model))
            explicit = previous(explicit)
        require(explicit["diagnostic"]["code"] == code and
                explicit["status"] == contract["status"] == ("unsupported" if pending else "invalid")
                and contract["kind"] == "conversion-prerequisites"
                and contract["action"] == ("create-cast" if create else "drop-cast")
                and contract["resolution"] == ("registration" if pending else "catalog-independent-refutation")
                and explicit["evidence"] == "none", (sql, explicit))
    elif "DATABASE" in sql.split()[:2] and model.get("diagnostic", {}).get("code") == "postgresql.42601":
        require(explicit["status"] == "invalid" and explicit["diagnostic"]["code"] == "postgresql.42601"
                and explicit["refutation"] == "catalog-check" and "outputCatalog" not in explicit,
                (sql, explicit))
    elif sql.startswith("CREATE TABLESPACE ") and "LOCATION 'value_1'" in sql:
        require(explicit["status"] == "invalid" and explicit["diagnostic"]["code"] == "tablespace.relative_location"
                and explicit["staticContract"]["kind"] == "tablespace-prerequisites"
                and explicit["refutation"] == "tablespace-declaration" and "outputCatalog" not in explicit,
                (sql, explicit))
    else:
        from check_cluster_lookup_cli import restore
        explicit = restore(explicit, model.get("diagnostic", {}).get("code", "postgresql.00000").split(".")[-1])
        kind = "database" if "DATABASE" in sql.split()[:2] else "tablespace"
        require(explicit["status"] == "unsupported" and explicit["staticContract"]["kind"] == kind + "-prerequisites"
                and explicit["staticContract"]["resolution"] == "registration", (sql, explicit))
    # Only missing databases, absent tablespaces or relative LOCATION
    # names are approved outside rollback. All positive casts are rolled back.
    try:
        with db.transaction(force_rollback=True) if is_cast else nullcontext():
            db.execute(sql)
            if is_cast:
                rows = casts(db)
                effect, unchanged = {"integerCasts": {"casts": rows}}, not rows
            else:
                require(sql.startswith("DROP TABLESPACE IF EXISTS "), sql)
                name = sql.split()[4].rstrip(";").strip('"')
                require(not db.execute("SELECT FROM pg_tablespace WHERE spcname=%s", (name,)).fetchall(), sql)
                effect, unchanged = {"absentTablespace": {"name": name}}, True
            require(model["status"] == "valid" and model["initialAdministration"] == effect
                    and model.get("catalogUnchanged", False) is unchanged, (sql, model, effect))
    except psycopg.Error as error:
        require(model["status"] == "invalid" and model["diagnostic"]["code"] == "postgresql." + error.sqlstate,
                (sql, model, error.sqlstate))
        return error.sqlstate
    return "00000"


def reviewed(binary):
    data = probes()
    pairs = []
    for indexes, expected in REVIEWED:
        items = [data[i] for i in sorted(indexes)]
        require(all(r["mode"] == "default" for r in items), "mode changed")
        rows = [(r["sql"], typed(binary, r["sql"])[1]) for r in items]
        digest = hashlib.sha256(json.dumps(rows, separators=(",", ":")).encode()).hexdigest()
        require(digest == expected, ("unreviewed grammar command or rendering", digest))
        pairs.extend(rows)
    return pairs


def run(binary, bins):
    import psycopg
    pairs = reviewed(binary)
    with TemporaryDirectory() as tmp, connection(argparse.Namespace(local_bin=bins)) as pg, psycopg.connect(
            host=pg[pg.index("-h")+1], user=pg[pg.index("-U")+1], dbname="postgres", autocommit=True) as db:
        require(db.info.server_version == 160015, "expected PostgreSQL 16.15")
        inventory(db)
        schema = Path(tmp) / "empty.json"
        schema.write_text('{"tables":[]}')
        counts = Counter()
        for source, canonical in pairs:
            outcome = check(db, binary, source, canonical, schema)
            require(check(db, binary, canonical, canonical, schema) == outcome, source)
            counts[outcome] += 1
            require(not casts(db), "cast leaked after rollback")
        require(counts == {"00000": 10, "42P17": 21, "3D000": 6, "42601": 33, "42704": 17}, counts)
        for source, code in [("CREATE TABLESPACE extra_space OWNER absent_owner LOCATION ''", "42704"),
                             ("DROP TABLESPACE IF EXISTS extra_space", "00000"),
                             ("ALTER DATABASE witness_1 IS_TEMPLATE true", "3D000"),
                             ("ALTER DATABASE witness_1 ALLOW_CONNECTIONS DEFAULT", "3D000"),
                             ("ALTER DATABASE witness_1 CONNECTION LIMIT 2.0", "42601"),
                             ("CREATE CAST (integer AS integer[]) WITH INOUT AS ASSIGNMENT", "00000"),
                             ("CREATE CAST (integer[] AS integer) WITH INOUT AS IMPLICIT", "00000")]:
            require(check(db, binary, source, typed(binary, source)[1], schema) == code, source)
        inventory(db)
    for source in ["CREATE CAST (integer AS text) WITH INOUT", "DROP CAST (integer AS text)"]:
        require(typed(binary, source)[0]["profile"] != PROFILE, source)
    for source in ["ALTER TABLESPACE pg_global SET (random_page_cost=2)", "ALTER DATABASE template1 IS_TEMPLATE true"]:
        result, canonical = typed(binary, source)
        for row in (result, typed(binary, canonical)[0]):
            require(row["profile"] == PROFILE and row["status"] == "valid", (source, row))
    print("PASS: 87 paired grammar probes, nine additional controls, two exclusions", dict(counts))


if __name__ == "__main__":
    opts = argparse.ArgumentParser(description=__doc__)
    opts.add_argument("--local-bin", type=Path, required=True)
    opts.add_argument("--binary", type=Path, default=EXE)
    args = opts.parse_args()
    run(args.binary.resolve(), args.local_bin.resolve())
