#!/usr/bin/env python3
"""Compare sixteen vendored routine DROPs with two independent closed-name inventories."""
import argparse
from collections import Counter
import json
from pathlib import Path
import re
from tempfile import TemporaryDirectory

from audit_supplied_statements import population
from check_address_production_pairs_cli import checked_report
from check_assurance_cli import EXE
from check_domain_production_pairs_cli import typed
from check_initial_database_transitions_cli import local_cluster
from check_object_owner_cli import catalog_row
from check_postgresql_bootstrap_cli import fingerprint
from check_postgresql_grammar_cli import COMMIT, require
from check_postgresql_raw_actions_cli import digest
from check_removal_production_pairs_cli import ACTORS, scalar
from check_sql_polymorphic_families_cli import assurance

# These indices are independent of current compact or enriched parser decisions.
# Include the empty-table onek site even when its composite is known elsewhere.
MODES = {62, 221, 269, 270}
GUARDED = {90: "42704", 91: "3F000"}
APPLICATION = {5, 6, 7, 8, 78, 79, 109, 126, 134, 243}
SOURCES = "5858a8f73e7f9741171964ce7badf5ff0e9886665e3bff45d95a12471180d6f5"
SYNTAX = "bdc51e2cb2ad7ad0d124ac1ffbdc1f451e8b3c38fe66d2debb92d56a6a50fbfd"
# Includes both assurance tiers and negative controls, without installation-specific OIDs.
PRIOR = {
    "vacant": "bd6c12dee13af2a8bf38a4113410aae415035f6cf1d5514dcf470b4e74a5c4d4",
    "present": "7209503d20bd3e5049ea92c0cb183ab1857f3075918dc6565cf17a23980e9d1f",
}
PROFILE = "sqlean-pg16-routine-drop-catalog-v0.1"
# These are real public types representing the names in a controlled catalog.
# In particular hstore here is a user enum, without extension-owned routines.
ENUMS = ["hstore", "rainbow", "base_type"]
COMPOSITES = ["p2", "onek"]
DOMAINS = ["myvarchar", "priv_testdomain1"]
APP_TYPES = ENUMS + COMPOSITES + DOMAINS


def sites(report):
    rows = [r for r in population(report).values()
            if re.match(r"^DROP\s+(?:FUNCTION|PROCEDURE|ROUTINE)\b", r["canonical"], re.I)]
    require(len(rows) == 354, "routine DROP population changed")
    selected = [(i, rows[i]["locations"][0][:2], rows[i]["sql"], rows[i]["canonical"])
                for i in sorted(MODES | GUARDED.keys() | APPLICATION)]
    require(len(selected) == 16 and fingerprint(selected) == SOURCES, "changed routine DROP sites")
    return selected


def inventory(db, names, present):
    keys, objects = [], []

    def include(cat, field, owner, namespace, values, **extra):
        keys.extend([cat, v] for v in values)
        where = field + " IN (" + ",".join(map(repr, values)) + ")"
        query = catalog_row(cat, field, owner, where, ns=namespace, **extra)
        objects.extend(obj for obj, in db.execute(query))

    include("pg_namespace", "nspname", "nspowner", None, ["pg_catalog", "public", "no_such_schema"])
    include("pg_proc", "proname", "proowner", "pronamespace", names, kind="prokind", args="proargtypes::oid[]")
    include("pg_type", "typname", "typowner", "typnamespace",
            ["int4", "_int4", "text", "no_such_type", *APP_TYPES, *("_" + n for n in APP_TYPES)],
            kind="typtype", array_oid="nullif(typarray,0)", implicit="typsubscript='array_subscript_handler'::regproc")
    owner = scalar(db, f"""SELECT json_build_object('database',current_database(),'actor',current_user,
        'sessionUser',session_user,'roles',({ACTORS}),'searchPath',current_schemas(true),
        'usableSchemas',ARRAY(SELECT nspname FROM pg_namespace WHERE has_schema_privilege(oid,'USAGE')
          ORDER BY nspname))""")
    require(owner["searchPath"] == ["pg_catalog", "public"] and scalar(db, "SELECT pg_my_temp_schema()=0")
            and any(r["name"] == owner["actor"] and r["superuser"] for r in owner["roles"]), owner)
    require({o["name"] for o in objects if o["catalog"] == "pg_namespace"} == {"public", "pg_catalog"}
            and not any(o["catalog"] == "pg_proc" for o in objects), "unexpected namespace or routine")
    types = {o["name"]: o for o in objects if o["catalog"] == "pg_type"}
    expected = {"int4", "_int4", "text"}
    if present:
        expected.update(APP_TYPES + ["_" + n for n in APP_TYPES])
    require(set(types) == expected and all(t["schema"] == ("pg_catalog" if n in {"int4", "_int4", "text"}
                                                            else "public") for n, t in types.items()), types)
    for n in ["int4"] + (APP_TYPES if present else []):
        require(types[n]["arrayOid"] == types["_" + n]["oid"] and types["_" + n]["implicitArray"], n)
    return dict(owner, objects=sorted(objects, key=lambda o: (o["catalog"], o["oid"])), closedNames=keys)


def observe(db, sql):
    import psycopg
    try:
        with db.transaction(force_rollback=True):
            db.execute(sql, prepare=False)
            require(not scalar(db, "SELECT EXISTS (SELECT FROM pg_proc WHERE pronamespace='public'::regnamespace)"),
                    ("unexpected public routine", sql))
        return "00000"
    except psycopg.Error as exc:
        return exc.sqlstate


def verify(row, code):
    require(row["profile"] == PROFILE and row["externalConditions"], row)
    common = dict(assurance="declarative", profile=PROFILE, externalConditions=row["externalConditions"])
    if code == "00000":
        require(row == dict(common, status="valid", evidence="declarative-derivation", typePrecision="exact",
                            outputColumns=[], outputCollations=[], catalogUnchanged=True, resolvedRoutineOids=[None],
                            removedAddresses=[]), row)
    else:
        require(row["diagnostic"]["code"] == "postgresql." + code and row["diagnostic"]["message"] and
                row == dict(common, status="invalid", evidence="none", refutation="routine-drop-lookup",
                            diagnostic=row["diagnostic"]), row)


def replay(args, db, path, selected, label):
    present = label == "present"
    names = sorted({canonical.split('"')[1] for _, _, _, canonical in selected})
    facts = inventory(db, names, present)
    # Remove guards to expose the two distinct reasons for a successful skip.
    controls = [(i, loc, sql.replace(" IF EXISTS ", " "), canon.replace(" IF EXISTS ", " "))
                for i, loc, sql, canon in selected if i in GUARDED]
    rows = selected + controls
    states = ["00000" if i in GUARDED else "42883" if present or i in MODES else "42704"
              for i, *_ in selected] + list(GUARDED.values())
    for (_, _, src, canon), state in zip(rows, states, strict=True):
        for sql in (src, canon):
            actual = observe(db, sql)
            require(actual == state, (label, sql, actual, state))
    require(inventory(db, names, present) == facts, "inventory changed after rollback")

    def check(owners, expected):
        env = dict(tables=[], objectOwners=owners)
        left, right = [typed(args.binary, path, [r[j] for r in rows], env) for j in (2, 3)]
        require(fingerprint([[*r, d["ast"]] for r, d in zip(selected, left[:len(selected)], strict=True)]) == SYNTAX,
                ("changed typed input", label))
        results = []
        for (_, _, src, canon), a, b, code in zip(rows, left, right, expected, strict=True):
            doc = a["static"]
            require(a["ast"] == b["ast"] and a["canonical"] == b["canonical"] == canon and doc == b["static"],
                    ("round trip", label, src))
            if code is None:
                require(doc["status"] == "unsupported" and doc["evidence"] == "none", (src, doc))
            else:
                verify(doc, code)
            for sql in (src, canon):
                require(assurance(args.binary, sql, "contract", path) == doc, (label, sql))
                checked = checked_report(args.binary, path, sql, doc)
            results.append([doc, checked])
        return results

    # With no closed type/schema keys, an empty pg_proc cannot prove which
    # error occurs first. Conversely a failed type lookup precedes pg_proc.
    full = check(facts, states)
    open_types = dict(facts, closedNames=[k for k in facts["closedNames"] if k[0] == "pg_proc"])
    open_procs = dict(facts, closedNames=[k for k in facts["closedNames"] if k[0] != "pg_proc"])
    unseen = check(open_types, [None] * len(rows))
    early = check(open_procs, [None if code == "42883" else code for code in states])
    history = fingerprint([rows, states, full, unseen, early])
    require(history == PRIOR[label], ("historical lookup drift", label, history))
    return dict(snapshotSha256=fingerprint(facts), closedNamesSha256=fingerprint(facts["closedNames"]),
                historicalSha256=history, native=Counter(states[:len(selected)]), unguarded=states[len(selected):],
                openTypesDeferred=len(rows), openRoutinesDeferred=states.count("42883"),
                nativeChecks=2*len(rows), typedForms=6*len(rows), directAssuranceChecks=12*len(rows))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--local-bin", type=Path, required=True)
    parser.add_argument("--vendored-report", type=Path, required=True)
    parser.add_argument("--report-json", type=Path)
    args = parser.parse_args()
    binary, pg, driver = digest(args.binary), digest(args.local_bin / "postgres"), digest(Path(__file__))
    selected = sites(args.vendored_report)
    with TemporaryDirectory(prefix="sqlean-lookup-") as tmp, local_cluster(args.local_bin) as db:
        db.execute("SET search_path=public")
        path = Path(tmp) / "schema.json"
        vacant = replay(args, db, path, selected, "vacant")
        for n in ENUMS:
            db.execute(f"CREATE TYPE public.{n} AS ENUM ('v')")
        for n in COMPOSITES:
            db.execute(f"CREATE TYPE public.{n} AS (x int)")
        for n in DOMAINS:
            db.execute(f"CREATE DOMAIN public.{n} AS text")
        present = replay(args, db, path, selected, "present")
    require((binary, pg, driver) == (digest(args.binary), digest(args.local_bin / "postgres"), digest(Path(__file__))),
            "binary, PostgreSQL or driver changed")
    result = dict(binarySha256=binary, postgresSha256=pg, driverSha256=driver, serverVersion=160015,
                  postgresCommit=COMMIT, sourcesSha256=SOURCES, syntaxSha256=SYNTAX,
                  selected=len(selected), locations=[[i, *loc] for i, loc, *_ in selected],
                  vacant=vacant, present=present)
    if args.report_json:
        args.report_json.write_text(json.dumps(result, sort_keys=True, indent=2) + "\n")
    print("Closed routine lookups", len(selected), vacant["native"], present["native"])


if __name__ == "__main__":
    main()
