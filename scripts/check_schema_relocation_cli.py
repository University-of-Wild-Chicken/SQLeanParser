#!/usr/bin/env python3
"""Compare SET SCHEMA decisions and missing physical rows with PostgreSQL 16.15."""
import argparse
from collections import Counter
from pathlib import Path
from tempfile import TemporaryDirectory

import check_object_prerequisites_cli as fixture
from check_assurance_cli import EXE
from check_postgresql_grammar_cli import require

base = fixture.base
ORDINARY = [0, 2, *range(5, 12)]
FUNCTIONS = [24, 26, 27, 28, 31, 32]
CORE = ORDINARY + [12] + FUNCTIONS


def transition(db, sql, schemas, row):
    """Read both physical lists independently before and after the operation."""
    inv = schemas["catalogObjects"]["inventory"]
    objects = inv["owners"]["objects"]
    query = base.location_sql(objects, inv["members"])
    before = base.read(db, query)
    address = row["address"]
    change = row["namespaceChange"]
    require(not row["catalogUnchanged"] and "outputNamespaces" not in row and
            change == {"schemaOid": change["schemaOid"], "updateNormalDependency": True},
            ("namespace patch", sql, row))
    old, = (l for l in before["locations"] if l["address"] == address)
    require(old["schemaOid"] != change["schemaOid"] and address["subId"] == 0, (sql, address, change))
    expected = {
        name: [dict(l, schemaOid=change["schemaOid"]) if l["address"] == address else l for l in rows]
        for name, rows in before.items()
    }
    with db.transaction(force_rollback=True):
        db.execute(sql)
        actual = base.read(db, query)
        require(actual == expected, (sql, "namespace or dependency", expected, actual))


def catalogs(forms):
    # The first four selections are from the earlier partial-move comparison.
    core = fixture.SETUP["core"]
    group = fixture.NAMESPACED.replace("SCHEME", "witness_1")
    duplicate = group + """
        CREATE STATISTICS witness_1.witness_1 ON n,v FROM public.witness_1;
        CREATE FUNCTION witness_1.witness_1() RETURNS integer LANGUAGE SQL RETURN 2;
        CREATE FUNCTION witness_1."authorization"() RETURNS integer LANGUAGE SQL RETURN 3;"""
    routine = [forms[i] for i in FUNCTIONS]
    commands = [forms[i] for i in CORE]
    qualified = [q.replace(" witness_1 ", " fresh.witness_1 ", 1) for q in (forms[i] for i in ORDINARY)]
    marked = [
        f"ALTER {k} witness_1({mode}integer) SET SCHEMA witness_1"
        for k in ("PROCEDURE", "ROUTINE") for mode in ("", "IN ", "j IN ")
    ]
    absent = [
        ("missing-" + label, fixture.SETUP[label], [
            "ALTER PROCEDURE witness_1(int) SET SCHEMA missing",
            "ALTER ROUTINE witness_1(int) SET SCHEMA missing",
        ]) for label in ("absent", "core", "qualified", "domain", "procedures")
    ]
    return absent + [
        ("core", core, commands),
        ("core-reader", core + "CREATE ROLE reader; SET LOCAL ROLE reader;", [forms[i] for i in [16, 17]]),
        ("qualified", fixture.SETUP["qualified"], [forms[23]]),
        ("domain", fixture.SETUP["domain"], [forms[i] for i in [1, 3, 12, 27, 28, 31, 32]]),
        ("collision", core + duplicate, [forms[i] for i in ORDINARY] + routine),
        ("nonowner", core + """CREATE ROLE reader;
            GRANT USAGE, CREATE ON SCHEMA witness_1 TO reader; SET LOCAL ROLE reader;""", commands),
        ("qualified-source", fixture.ROLE + fixture.OP + """
            CREATE SCHEMA witness_1; CREATE SCHEMA fresh;
            CREATE TABLE fresh.t(n int, v int);
            CREATE STATISTICS fresh.witness_1 ON n,v FROM fresh.t;""" +
         fixture.NAMESPACED.replace("SCHEME", "fresh"), qualified),
        ("overloads", core + """
            CREATE FUNCTION witness_1.witness_1(int) RETURNS integer LANGUAGE SQL RETURN 2;
            CREATE FUNCTION witness_1."authorization"(int) RETURNS integer LANGUAGE SQL RETURN 3;""", routine),
        ("procedures", fixture.PROC + "CREATE SCHEMA witness_1;", [
            f"ALTER {kind} {target}{args} SET SCHEMA witness_1"
            for target in ('"authorization"', "witness_1")
            for kind in ("PROCEDURE", "ROUTINE") for args in ("", "()")
        ]),
        ("input", "CREATE SCHEMA witness_1; CREATE PROCEDURE witness_1(IN v int) LANGUAGE SQL AS $$ SELECT 42 $$;", marked),
        ("output", "CREATE SCHEMA witness_1; CREATE PROCEDURE witness_1(OUT v int) LANGUAGE SQL AS $$ SELECT 42 $$;", marked),
        ("defaults", """CREATE SCHEMA witness_1;
            CREATE DEFAULT CONVERSION public.witness_1 FOR 'UTF8' TO 'LATIN1' FROM pg_catalog.utf8_to_iso8859_1;
            CREATE DEFAULT CONVERSION witness_1.fresh FOR 'UTF8' TO 'LATIN1' FROM pg_catalog.utf8_to_iso8859_1;""",
         [forms[2]]),
    ]


def run(args, path, db, label, commands, schemas, results):
    import check_address_lookup_cli as lookup
    from check_partial_moves_cli import native

    for reg, state, _ in lookup.inputs(schemas):
        if (label in ("input", "output") or label.startswith("missing-")) and reg == "objectOwners":
            continue
        schema = {"tables": [], reg: state}
        left = base.typed(args.binary, path, commands, schema)
        canonical = [doc["canonical"] for doc in left]
        right = base.typed(args.binary, path, canonical, schema)
        for i, (q, c, a, b) in enumerate(zip(commands, canonical, left, right, strict=True)):
            row = a["static"]
            code = native(db, q)
            key = (label, reg, q, c, code)
            require(a["ast"] == b["ast"] and row == b["static"] and b["canonical"] == c, key)
            if label in ("input", "output"):
                kind = q.split()[1]
                mode = 'IN "j" ' if "j IN" in q else "IN " if "IN " in q else ""
                expected = f'ALTER {kind} "witness_1"({mode}INTEGER) SET SCHEMA "witness_1";'
                if args.baseline:
                    # Compare the same two inputs on both binaries even when the
                    # previous renderer lost the argument name and explicit mode.
                    other, = base.typed(args.binary, path, [expected], schema)
                    require(other["static"]["status"] == "unsupported", key)
                    c = expected
                    key = (label, reg, q, c, code)
                else:
                    require(c == expected, (key, expected))
            require(code == native(db, c), key)
            if args.baseline:
                require(row["status"] == "unsupported", (key, row))
            elif code == "00000":
                require(row["status"] == "valid" and row["externalConditions"]
                        and row["outputColumns"] == [] and row["evidence"] == "declarative-derivation", (key, row))
                for text in (q, c):
                    transition(db, text, schemas, row)
            else:
                require(row["status"] == "invalid" and row["externalConditions"]
                        and row["diagnostic"]["code"] == "postgresql." + code
                        and row["refutation"] == ("schema-move-lookup" if label in ("core-reader", "output")
                                                   or label.startswith("missing-") else "schema-move-object")
                        and not any(k.startswith("output") for k in row) and "namespaceChange" not in row,
                        (key, row))
            if i == 0 and not args.baseline:
                for text in (q, c):
                    base.checked_report(args.binary, path, text, row)
            results.append(key)


def guards(args, path, schemas):
    owners = schemas["objectOwners"]
    for sql, closed in [
        ("ALTER TYPE witness_1 SET SCHEMA witness_1", ("pg_type", "witness_1")),
        ("ALTER STATISTICS witness_1 SET SCHEMA witness_1", ("pg_namespace", "witness_1")),
        ("ALTER OPERATOR CLASS witness_1 USING witness_1 SET SCHEMA witness_1", ("pg_am", "witness_1")),
        ("ALTER FUNCTION witness_1() SET SCHEMA witness_1", ("pg_proc", "witness_1")),
        ("ALTER EXTENSION witness_1 SET SCHEMA witness_1", None),
    ]:
        keys = [k for k in owners["closedNames"] if tuple(k) != closed]
        doc, = base.typed(args.binary, path, [sql], {"tables": [], "objectOwners": dict(owners, closedNames=keys)})
        require(doc["static"]["status"] == "unsupported" and "namespaceChange" not in doc["static"], sql)


def main():
    import check_partial_moves_cli as partial

    parser = argparse.ArgumentParser()
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--local-bin", type=Path, required=True)
    parser.add_argument("--baseline", action="store_true")
    args = parser.parse_args()
    results = []
    require(base.digest(fixture.SETUP) == fixture.FIXTURES, "changed private catalogs")
    with TemporaryDirectory() as tmp, fixture.local(args.local_bin) as db:
        path = Path(tmp) / "catalog.json"
        plans = catalogs(partial.forms(args.binary, path))
        for label, setup, sql in plans:
            with db.transaction(force_rollback=True):
                if setup:
                    db.execute(setup)
                schemas, _ = fixture.catalog(db)
                run(args, path, db, label, sql, schemas, results)
                if label == "core":
                    guards(args, path, schemas)
    counts = dict(sorted(Counter(k[-1] for k in results).items()))
    require(len(results) == 287 and counts == {
        "00000": 148, "42501": 54, "42710": 33, "42723": 18, "42809": 6, "42883": 28,
    } and base.digest(results) == "93345e5c2911fd91992e9ca6784511cfb15f34f5d8b88f2705114824f4565a4e",
            ("schema relocation drift", counts, base.digest(results)))
    print("Namespace relocations", len(results), counts, base.digest(results))


if __name__ == "__main__":
    main()
