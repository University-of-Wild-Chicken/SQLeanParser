#!/usr/bin/env python3
"""Replay typed SET SCHEMA lookups against private PostgreSQL 16.15 ownership projections."""
import argparse
from collections import Counter
from pathlib import Path
from tempfile import TemporaryDirectory

import check_address_lookup_cli as lookup
import check_object_prerequisites_cli as fixture
from check_assurance_cli import EXE
from check_postgresql_grammar_cli import require

base = fixture.base
ROUTINES = [178, 182, 183, 4317, 4318, 4322, 4323, 4325, 4326]
BOTH_MISSING = "ALTER AGGREGATE missing.fresh(missing) SET SCHEMA missing"
EXTRA = [
    BOTH_MISSING,
    "ALTER AGGREGATE missing.fresh(integer) SET SCHEMA missing",
    "ALTER FUNCTION witness_1() SET SCHEMA missing",
    "ALTER FUNCTION witness_1(integer) SET SCHEMA witness_1",
    "ALTER FUNCTION missing.fresh(missing) SET SCHEMA missing",
    "ALTER FUNCTION missing.fresh(integer) SET SCHEMA missing",
    "ALTER TYPE pg_temp.missing SET SCHEMA witness_1",
    "ALTER OPERATOR CLASS missing.fresh USING heap SET SCHEMA missing",
    "ALTER OPERATOR FAMILY fresh USING btree SET SCHEMA witness_1",
    "ALTER OPERATOR FAMILY missing.fresh USING missing SET SCHEMA missing",
    "ALTER OPERATOR FAMILY missing.fresh USING btree SET SCHEMA missing",
    "ALTER AGGREGATE witness_1(*) SET SCHEMA missing",
    "ALTER PROCEDURE witness_1() SET SCHEMA missing",
    "ALTER PROCEDURE witness_1(int) SET SCHEMA missing",
    "ALTER ROUTINE witness_1(int) SET SCHEMA missing",
    "ALTER DOMAIN missing SET SCHEMA witness_1",
    "ALTER TYPE witness_1 SET SCHEMA pg_temp",
    "ALTER EXTENSION plpgsql SET SCHEMA missing",
]


def forms(binary, path):
    from check_move_transitions_cli import generated
    probes = base.probes() + base.probes(True)
    ids = sorted(
        i for lo, hi in base.RANGES + base.ADJACENT for i in range(lo, hi + 1)
        if base.family(probes[i]["sql"]) == "schemaMoveState" and i not in base.EARLY
    )
    sql = [probes[i]["sql"] for i in ids]
    rows = base.typed(binary, path, sql, {"tables": []})
    pairs = [(i, q, r["canonical"]) for i, q, r in zip(ids, sql, rows, strict=True)]
    require(len(ids) == 24 and base.digest(pairs) == lookup.MOVE_PAIRS
            and all(generated(i, row["static"])["status"] == "unsupported"
                    for i, row in zip(ids, rows, strict=True)), "move pairs")
    more = [probes[i]["sql"] for i in ROUTINES]
    records = base.typed(binary, path, more, {"tables": []})
    pairs = [(i, q, x["canonical"]) for i, q, x in zip(ROUTINES, more, records, strict=True)]
    require(base.digest(pairs) == "71df6b73f92b499bb177bd3b91ce75beefdde6deb06e8a4a7d4d3a2fb90c73b3"
            and all(generated(i, x["static"])["status"] == "unsupported"
                    for i, x in zip(ROUTINES, records, strict=True)), "routine move pairs")
    return sql + more


def native(db, sql):
    import psycopg

    try:
        with db.transaction(force_rollback=True):
            db.execute(sql)
        return "00000"
    except psycopg.Error as exc:
        return exc.sqlstate


def unchanged(db, sql, schemas, address):
    inv = schemas["catalogObjects"]["inventory"]
    objects = inv["owners"]["objects"]
    obj, = (o for o in objects if (o["catalog"], o["oid"]) == (address["catalog"], address["oid"]))
    require(address["subId"] == 0 and obj["name"] == obj["schema"] == "witness_1", (sql, obj))
    classes = {
        "FUNCTION": "pg_proc", "PROCEDURE": "pg_proc", "ROUTINE": "pg_proc", "TYPE": "pg_type",
        "DOMAIN": "pg_type", "COLLATION": "pg_collation", "CONVERSION": "pg_conversion",
        "OPERATOR CLASS": "pg_opclass", "OPERATOR FAMILY": "pg_opfamily", "STATISTICS": "pg_statistic_ext",
        "TEXT SEARCH PARSER": "pg_ts_parser", "TEXT SEARCH TEMPLATE": "pg_ts_template",
        "TEXT SEARCH DICTIONARY": "pg_ts_dict", "TEXT SEARCH CONFIGURATION": "pg_ts_config",
    }
    target, = (k for k in classes if sql.upper().startswith("ALTER " + k + " "))
    require(address["catalog"] == classes[target], (sql, address))
    if address["catalog"] == "pg_proc":
        require(obj["kind"] == ("f" if target == "FUNCTION" else "p"), (sql, obj))
    query = base.location_sql(objects, inv["members"])
    before = base.read(db, query)
    require(any(loc["address"] == address for loc in before["locations"]), (sql, address))
    with db.transaction(force_rollback=True):
        db.execute(sql)
        require(base.read(db, query) == before, (sql, address, "namespace or dependency changed"))


def replay(args, path, db, label, sql, results, prior_counts):
    schemas, _ = fixture.catalog(db)
    expected = [native(db, q) for q in sql]
    for key, state, _ in lookup.inputs(schemas):
        schema = {"tables": [], key: state}
        rows = base.typed(args.binary, path, sql, schema)
        canonical = [x["canonical"] for x in rows]
        rendered = base.typed(args.binary, path, canonical, schema)
        if args.baseline:
            prior = base.typed(args.baseline, path, sql, schema)
        for i, (q, c, x, y, code) in enumerate(zip(sql, canonical, rows, rendered, expected, strict=True)):
            row = x["static"]
            case = (label, key, i, q)
            require(x["ast"] == y["ast"] and row == y["static"] and c == y["canonical"], case)
            require(native(db, c) == code, (case, c, "canonical SQLSTATE"))
            alternate = q.startswith(("ALTER ROUTINE", "ALTER PROCEDURE", "ALTER FUNCTION"))
            profile = "object-schema-dependencies" if alternate else "catalog-schema-moves"
            require(row["profile"] == "sqlean-pg16-" + profile + "-v0.1", (case, row))
            if row["status"] == "invalid":
                require(row["refutation"] in ("schema-move-lookup", "schema-move-destination", "schema-move-object")
                        and row["externalConditions"] and code != "00000", (case, code, row))
                require(row["diagnostic"]["code"] == "postgresql." + code and not any(
                    k.startswith("output") for k in row), (case, code, row))
            elif row["status"] == "valid":
                require(code == "00000" and row["evidence"] == "declarative-derivation"
                        and row["externalConditions"] and row["outputColumns"] == []
                        and "outputNamespaces" not in row, (case, code, row))
                for text in (q, c):
                    if row["catalogUnchanged"]:
                        require("namespaceChange" not in row, (case, row))
                        unchanged(db, text, schemas, row["address"])
                    else:
                        from check_schema_relocation_cli import transition
                        transition(db, text, schemas, row)
            else:
                require(row["status"] == "unsupported" and row["diagnostic"]["code"] == (
                    "alter_object.state" if alternate else "schema_move.catalog")
                        and "refutation" not in row and "outputNamespaces" not in row, (case, row))
            if key == "renameState" and (label, i) in {
                ("absent", 5), ("qualified", 14), ("core", 25), ("domain-reader", 12),
                ("core-missing", 0), ("absent-extra", 0), ("stationary", 0), ("stationary", 3),
            }:
                for text in (q, c):
                    base.checked_report(args.binary, path, text, row)
            if args.baseline:
                old = prior[i]["static"]
                if q == BOTH_MISSING and key == "catalogObjects":
                    require(old["diagnostic"]["code"] == "postgresql.3F000" and code == "42704",
                            (case, old, code))
                else:
                    require(old == row or (old["status"] == "unsupported"
                            and row["status"] in ("invalid", "valid")), case)
                prior_counts[old["status"], row["status"]] += 1
            results.append((label, key, i, code, row.get("refutation"), row["status"]))


def guards(args, path, db):
    schemas, _ = fixture.catalog(db)
    owners = schemas["objectOwners"]
    # A complete name with no visible candidates no longer needs proallargtypes.
    for kind in ("PROCEDURE", "ROUTINE"):
        sql = f"ALTER {kind} witness_1(int) SET SCHEMA missing"
        doc, = base.typed(args.binary, path, [sql], {"tables": [], "objectOwners": owners})
        row = doc["static"]
        require(native(db, sql) == "42883" and row["status"] == "invalid"
                and row["diagnostic"]["code"] == "postgresql.42883", (sql, row))
    # Verify the argument-before-source order with the full namespace
    # registration as well as with the projected address inventories.
    state, _ = base.moves(db, schemas["catalogObjects"])
    for text, sqlstate in [(BOTH_MISSING, "42704"), (EXTRA[1], "3F000")]:
        x, = base.typed(args.binary, path, [text], state)
        require(native(db, text) == sqlstate, text)
        base.compare(x["static"], (sqlstate, None), (-1, text))
        if args.baseline:
            old, = base.typed(args.baseline, path, [text], state)
            require(old["static"]["diagnostic"]["code"] == "postgresql.3F000", text)

    def opened(cat, name):
        return {**owners, "closedNames": [key for key in owners["closedNames"] if key != [cat, name]]}

    absent = "ALTER COLLATION missing SET SCHEMA witness_1"
    method = "ALTER OPERATOR FAMILY missing USING missing SET SCHEMA fresh"
    dst = "ALTER EXTENSION plpgsql SET SCHEMA missing"
    cases = [
        ({"objectOwners": opened("pg_collation", "missing")}, absent),
        ({"objectOwners": opened("pg_am", "missing")}, method),
        ({"objectOwners": opened("pg_namespace", "missing")}, dst),
        ({"objectOwners": {**owners, "objects": 2 * owners["objects"]}}, absent),
        ({"objectOwners": owners, "unregistered": True}, method),
        ({"objectOwners": owners, "renameState": schemas["catalogObjects"]["inventory"]}, absent),
        ({"objectOwners": opened("pg_proc", "witness_1")}, "ALTER PROCEDURE witness_1(int) SET SCHEMA missing"),
        ({"objectOwners": owners}, "ALTER FUNCTION witness_1() DEPENDS ON EXTENSION missing"),
        ({"objectOwners": owners}, "ALTER TABLE witness_1 SET SCHEMA missing"),
    ]
    for fields, sql in cases:
        doc, = base.typed(args.binary, path, [sql], {"tables": [], **fields})
        row = doc["static"]
        require(row["status"] == "unsupported" and "refutation" not in row
                and "catalogUnchanged" not in row and "address" not in row, (sql, row))


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--local-bin", type=Path, required=True)
    parser.add_argument("--baseline", type=Path)
    args = parser.parse_args()
    require(base.digest(fixture.SETUP) == fixture.FIXTURES, "unreviewed private object catalogs")
    require(base.digest(EXTRA) == "dc493832fc33f092b3f20468bac8999495fd465ed090acb721eada63cddecf62",
            "unreviewed move controls")
    results, prior_counts = [], Counter()
    with TemporaryDirectory() as tmp, fixture.local(args.local_bin) as db:
        path = Path(tmp) / "catalog.json"
        sql = forms(args.binary, path)
        guards(args, path, db)
        for label in ("absent", "core", "qualified", "domain", "procedures"):
            with db.transaction(force_rollback=True):
                if fixture.SETUP[label]:
                    db.execute(fixture.SETUP[label])
                replay(args, path, db, label, sql, results, prior_counts)
                replay(args, path, db, label + "-missing",
                       [q.rsplit(" SET SCHEMA ", 1)[0] + " SET SCHEMA missing" for q in sql], results, prior_counts)
                replay(args, path, db, label + "-extra", EXTRA, results, prior_counts)
                if label in {"core", "domain"}:
                    db.execute("CREATE ROLE reader; SET LOCAL ROLE reader")
                    replay(args, path, db, label + "-reader", sql, results, prior_counts)
        require(len(results) == 1458 and
                base.digest(results) == "6ffaa6586d601b6e7c2e7fc4ea3df595ba841d01f8724ba85611acfc1ef622b2",
                ("lookup or schema move drift", base.digest(results)))
        with db.transaction(force_rollback=True):
            db.execute(fixture.SETUP["qualified"])
            db.execute("""CREATE FUNCTION witness_1.witness_1(int) RETURNS int LANGUAGE SQL RETURN $1;
                CREATE PROCEDURE witness_1.witness_1() LANGUAGE SQL AS $$SELECT 1$$""")
            fixed = [
                "ALTER FUNCTION witness_1.witness_1(integer) SET SCHEMA witness_1",
                "ALTER ROUTINE witness_1.witness_1() SET SCHEMA witness_1",
                "ALTER PROCEDURE witness_1.witness_1() SET SCHEMA witness_1",
                "ALTER ROUTINE witness_1.witness_1 SET SCHEMA witness_1",
            ]
            replay(args, path, db, "stationary", fixed, results, prior_counts)
    require(base.digest(results[1458:]) == "86a20cdef51d52c47592ee396114958213cb7b01fdaf0fe261277a6d012f8ea4",
            ("routine address drift", results[1458:]))
    require(len(results) == 1470 and Counter(r[-1] for r in results) ==
            {"invalid": 1356, "valid": 102, "unsupported": 12}, "schema move counts")
    if args.baseline:
        require(prior_counts == {
            ("unsupported", "invalid"): 1157, ("invalid", "invalid"): 199,
            ("unsupported", "unsupported"): 12, ("unsupported", "valid"): 102,
        }, ("baseline decisions", prior_counts))
        print("Resolved 1,259 previous deferrals. Corrected the aggregate SQLSTATE in five projections.")
    print("1,470 PostgreSQL 16.15 schema move cases, 42 unchanged, 60 moved, 1,356 refused and 12 deferred.")


if __name__ == "__main__":
    main()
