#!/usr/bin/env python3
"""ALTER routine properties under open names and five isolated PostgreSQL 16.15 inventories."""
import argparse
from collections import Counter
from copy import deepcopy
import json
from pathlib import Path
from tempfile import TemporaryDirectory

import psycopg

from check_address_production_pairs_cli import checked_report, digest
from check_assurance_cli import EXE
from check_domain_production_pairs_cli import typed
from check_initial_database_transitions_cli import local_cluster
from check_postgresql_production_pairs_cli import probes
from check_routine_properties_cli import ATTRS, OBJECTS

IDS = [26, 167, 168, 671, 672, 673, *range(675, 683), *range(3793, 3806),
       *[i for i in range(4032, 4075) if i not in (4034, 4039, 4044)]]
PIN = "4883ef94c3418f96e3e6cc92b237968514932d78fdb1846b229b8dd15e30f7cf"
EXCLUDED = {
    **dict.fromkeys((4035, 4040, 4045, 4058, 4059, 4060), "conflict"),
    **dict.fromkeys((167, 4037, 4038, 4041), "procedure"),
    **dict.fromkeys((3803, 3804, 3805, 4074), "parallel"),
    **dict.fromkeys((3795, 3799), "estimate"),
    **dict.fromkeys((671, 672, 681), "setting"),
}
TARGETS = 'public."authorization"', "public.witness_1"
SCENARIOS = {
    "absent": "",
    "scalar": ";".join(f"CREATE FUNCTION {t}() RETURNS int RETURN 1" for t in TARGETS),
    "procedure": ";".join(f"CREATE PROCEDURE {t}() LANGUAGE sql AS 'SELECT 1'" for t in TARGETS),
    "rows": ";".join(f"CREATE FUNCTION {t}() RETURNS SETOF int LANGUAGE sql AS 'SELECT 1'" for t in TARGETS),
    "overloaded": ";".join(
        f"CREATE FUNCTION {t}() RETURNS int RETURN 1; CREATE FUNCTION {t}(int) RETURNS int RETURN $1"
        for t in TARGETS),
}
OUTCOMES = {
    "absent": "dd92e287d48944aed3ddf299e7c9dc99bd2404ae2217fd8a663ebe19bb7b9b74",
    "scalar": "962f4bff28c60d910ea39c5bf305ba083dc549507ef336a5a7d2e0f27549711a",
    "procedure": "292d70b0c59a2fd338a6df59d230e58fa69b5baeec95c57c09eac3ec56401c0a",
    "rows": "b19d0117e87d28aa5686f5c9a4abe273b86aa4119e07f2089ec9dce1e78f7b8a",
    "overloaded": "f67f8bc5572a1118c370869e99f8385ab6a2c1721504022d6b3b33469aff9cc0",
}


def projection(query):
    # Use the same binary32 attribute and argument projections as the
    # complete routine property gate, restricted to these two names.
    prefix, sep, _ = query.partition("WHERE pronamespace='attrs'::regnamespace")
    assert sep
    return prefix + "WHERE pronamespace='public'::regnamespace AND proname IN ('authorization','witness_1')"


def inventory(db):
    actor, database, superuser = db.execute(
        "SELECT current_user,current_database(),rolsuper FROM pg_roles WHERE rolname=current_user").fetchone()
    search, = db.execute("SELECT current_schemas(true)").fetchone()
    assert search == ["pg_catalog", "public"] and superuser
    attrs, objects = [db.execute(projection(q)).fetchone()[0] or [] for q in [ATTRS, OBJECTS]]
    return dict(tables=[], alterObjectState=dict(database=database, actor=actor, ownedRoles=[actor],
                superuser=superuser, schemas=search, usable=search, writable=search, searchPath=search,
                extensions=[], objects=objects, dependencies=[]),
                routinePropertyState=dict(attributes=attrs, supports=[], current=[]))


def observe(db, sql):
    with db.transaction(force_rollback=True):
        try:
            db.execute(sql)
        except psycopg.Error as error:
            return error.sqlstate, None
        return "00000", db.execute(projection(ATTRS)).fetchone()[0] or []


def compact(i, item):
    cmd = item["ast"]["routineProperties"]["command"]
    doc = item["static"]
    contract = doc["staticContract"]
    assert contract["kind"] == "routine-property-prerequisites" and contract["conditions"]
    assert contract["name"] == cmd["identity"]["name"] and contract["routineKind"] == cmd["kind"]
    assert contract["inputTypes"] == cmd["identity"]["arguments"]
    assert len(contract["actions"]) == len(cmd["properties"])
    assert "alterObjectState" in contract["obligations"] and "routinePropertyState" in contract["obligations"]
    assert contract["obstruction"] == EXCLUDED.get(i)
    if i not in (4032, 4042):
        assert not any(key.startswith("output") for key in doc)
    if i in EXCLUDED:
        assert doc["status"] == "invalid" and doc["refutation"] == "all-routine-property-catalogs"
        assert doc["diagnostic"]["code"] == "routine_property." + EXCLUDED[i]
    else:
        from check_routine_attributes_cli import GENERATED
        assert i in GENERATED and doc["externalConditions"]
        update = doc["routineAttributes"]
        if i in (4032, 4042):
            assert doc["status"] == "valid" and update["sqlstate"] is None
            attr, = update["before"]["attributes"]
            assert update["after"]["attributes"] == [dict(attr, strict=True)]
        else:
            assert doc["status"] == "invalid" and doc["diagnostic"]["code"] == "postgresql.42883"
            assert update["after"] is None and update["sqlstate"] == "42883"


def compare(i, doc, observation, state):
    code, attrs = observation
    assert "staticContract" not in doc
    if code == "00000":
        assert i not in EXCLUDED and doc["status"] == "valid", (i, doc)
        assert doc["outputRoutinePropertyState"] == dict(state["routinePropertyState"], attributes=attrs), (i, doc, attrs)
    else:
        assert doc["status"] == "invalid" and doc["diagnostic"]["code"] == "postgresql." + code, (i, code, doc)
        assert "outputRoutinePropertyState" not in doc


def controls(path, state):
    for missing in ("alterObjectState", "routinePropertyState"):
        partial = {k: v for k, v in state.items() if k != missing}
        item, = typed(EXE, path, ["ALTER FUNCTION AUTHORIZATION STRICT"], partial)
        doc = item["static"]
        assert "staticContract" not in doc and "outputRoutinePropertyState" not in doc
        if missing == "routinePropertyState":
            assert doc["status"] == "valid" and doc["routinePropertyUpdate"]["writes"] == [{"strict": True}]
        else:
            assert doc["status"] == "unsupported" and "routinePropertyUpdate" not in doc
    damaged = deepcopy(state)
    attrs = damaged["routinePropertyState"]["attributes"]
    attrs.append(attrs[0])
    item, = typed(EXE, path, ["ALTER FUNCTION AUTHORIZATION STRICT"], damaged)
    assert item["static"]["diagnostic"]["code"] == "routine_property.state"
    assert item["static"]["status"] == "invalid"


def run(path, db):
    corpus = probes() + probes(True)
    sql = [corpus[i]["sql"] for i in IDS]
    assert len(sql) == 67 and all(corpus[i]["mode"] == "default" for i in IDS)
    left = typed(EXE, path, sql, {"tables": []})
    canonical = [row["canonical"] for row in left]
    pairs = list(zip(IDS, sql, canonical, strict=True))
    assert digest(pairs) == PIN
    right = typed(EXE, path, canonical, {"tables": [], "rawModeVariables": []})
    for (i, s, c), a, b in zip(pairs, left, right, strict=True):
        assert a["ast"] == b["ast"] and a["static"] == b["static"], i
        compact(i, a)
        for form in (s, c):
            checked_report(EXE, path, form, a["static"])
    for item in typed(EXE, path, sql + canonical, None):
        doc = item["static"]
        assert doc["status"] == "invalid" and doc["diagnostic"]["code"] == "postgresql.42883"
        assert "staticContract" not in doc
    for label, setup in SCENARIOS.items():
        with db.transaction(force_rollback=True):
            db.execute("SET LOCAL search_path=pg_catalog,public")
            if setup:
                db.execute(setup)
            state = inventory(db)
            if label == "scalar":
                controls(path, state)
            a = typed(EXE, path, sql, state)
            b = typed(EXE, path, canonical, state)
            results = []
            for (i, s, c), before, after in zip(pairs, a, b, strict=True):
                actual = observe(db, s)
                assert actual == observe(db, c) and before["static"] == after["static"], (label, i)
                compare(i, before["static"], actual, state)
                if i in {26, 671, 672, 673, 675, 676, 677, 678, 679, 680, 681, 682, 3795, 3802, 4035, 4074}:
                    checked_report(EXE, path, c, before["static"])
                results.append((i, actual[0]))
            assert digest(results) == OUTCOMES[label]
            print("Routine properties", label, dict(Counter(x[1] for x in results)))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--local-bin", required=True)
    args = parser.parse_args()
    with local_cluster(args.local_bin) as db, TemporaryDirectory() as tmp:
        run(Path(tmp) / "schema.json", db)


if __name__ == "__main__":
    main()
