#!/usr/bin/env python3
"""Check the 60 ordered DROP routine pairs on compact, fresh and registered PostgreSQL 16 catalogs."""
import argparse
from collections import Counter
from copy import deepcopy
from pathlib import Path
from tempfile import TemporaryDirectory

import psycopg

from check_address_production_pairs_cli import checked_report, digest
from check_assurance_cli import EXE
from check_domain_production_pairs_cli import typed
from check_initial_database_transitions_cli import local_cluster
from check_postgresql_production_pairs_cli import probes
from check_removal_production_pairs_cli import FAMILY

IDS = sorted(i for i, key in FAMILY.items() if key == "routineDropState" and i < 30000)
PIN = "1d0be3ca661ed200ef61311823257a225472ec6f90b3648aa3620cc57f3e2f6f"
AUTH = 'public."authorization"'
WITNESS = "public.witness_1"
F0 = f"CREATE FUNCTION {AUTH}() RETURNS int RETURN 1"
F1 = f"CREATE FUNCTION {AUTH}(int) RETURNS int RETURN $1"
G0 = f"CREATE FUNCTION {WITNESS}() RETURNS int RETURN 1"
G1 = f"CREATE FUNCTION {WITNESS}(int) RETURNS int RETURN $1"
G2 = f"CREATE FUNCTION {WITNESS}(int,int) RETURNS int RETURN $1"
P0 = f"CREATE PROCEDURE {AUTH}() LANGUAGE sql AS 'SELECT 1'"
P1 = f"CREATE PROCEDURE {AUTH}(int) LANGUAGE sql AS 'SELECT 1'"
Q1 = f"CREATE PROCEDURE {WITNESS}(int) LANGUAGE sql AS 'SELECT 1'"
SCENARIOS = {
    "absent": [],
    "nullary": [F0, G0],
    "two-inputs": [F0, G1, G2],
    "procedure": [P0, Q1],
    "mixed": [F0, P1, Q1],
    "overloaded": [F0, F1, G0, G1],
}
OUTCOMES = {
    "absent": "392f5539b8b21677ba03c30cb8ee40f59ab632a2a533a3e9dc6ebdcafa0145e5",
    "nullary": "9c02dbe85e3a5db7a2ec0d32e583b63ed5223e5f7f31ae5b90423d54cbb73663",
    "two-inputs": "8370660340338504c41da9f98221571d7b7fb065e36c889c7f05cbe37697ac05",
    "procedure": "bf27abcd092ea16870a7fe5ef6e80593559dd164aa2c5d660cd145372284d0b1",
    "mixed": "037ee9f11af6224a1ead3fc2a8948b8ae5e5fba04c208225ab96affb4ced25bd",
    "overloaded": "1d37dddec461aafd7dd038d62e5875bb5e35240e917f15108f06a323337b3fcf"
}


def environment(definitions):
    return dict(tables=[], routineRegistry=dict(searchPath=["public"], definitions=definitions,
                dropConditions=dict(mayDropAll=True, noDependents=True)))


def public_oids(db):
    return {oid for oid, in db.execute("SELECT oid FROM pg_proc WHERE pronamespace='public'::regnamespace")}


def install(db, definitions):
    db.execute("SET LOCAL search_path=pg_catalog,public")
    assert not public_oids(db)
    installs = {}
    for sql in definitions:
        db.execute(sql)
        oid, = public_oids(db) - installs.keys()
        installs[oid] = sql
    return installs


def observe(db, installs, sql):
    with db.transaction(force_rollback=True):
        try:
            db.execute(sql)
        except psycopg.Error as error:
            return error.sqlstate, None
        remaining = public_oids(db)
        assert remaining <= installs.keys()
        return "00000", [sql for oid, sql in installs.items() if oid in remaining]


def compact(i, item):
    cmd = item["ast"]["routineRemoval"]["command"]
    from check_routine_drop_actions_cli import generated
    doc = generated(i, item)
    contract = doc["staticContract"]
    assert doc["status"] == "unsupported" and doc["diagnostic"]["code"] == "routine_drop.catalog"
    assert contract["kind"] == "routine-drop-prerequisites" and contract["conditions"]
    assert contract["routineKind"] == cmd["kind"] and contract["ifExists"] == cmd["ifExists"]
    assert contract["cascade"] == cmd["cascade"] and contract["specialization"] == "routineRegistry"
    assert "routineDropState" in contract["obligations"] and "outputRoutineRegistry" not in doc
    for target, source in zip(contract["targets"], [cmd["first"], *cmd["rest"]], strict=True):
        assert [target["name"]] == source["path"]
        if source["arguments"] is None:
            assert target["lookup"] == "unique-visible-kind" and target["inputTypes"] is None
        else:
            assert target["lookup"] == "exact-input-identity"
            assert target["inputTypes"] == ["INTEGER"] * len(source["arguments"])
        assert target["stockName"] == (i in {3559, 3567, 3568, 3572, 3573})


def compare(i, doc, observed, state):
    code, remaining = observed
    assert "staticContract" not in doc and "outputRoutineDropState" not in doc, (i, code, doc)
    if code == "00000":
        before = state["routineRegistry"]
        assert doc["status"] == "valid" and doc["outputRoutineRegistry"] == dict(before, definitions=remaining), (i, doc)
        assert doc["routineDropped"] == (remaining != before["definitions"])
    else:
        assert doc["status"] == "invalid" and doc["diagnostic"]["code"] == "postgresql." + code, (i, code, doc)
        assert "outputRoutineRegistry" not in doc and "routineDropped" not in doc


def controls(path):
    requests = ["DROP FUNCTION AUTHORIZATION", "DROP FUNCTION IF EXISTS AUTHORIZATION",
                "DROP FUNCTION AUTHORIZATION, witness_1", "DROP FUNCTION AUTHORIZATION CASCADE"]
    state = environment([F0])
    for field in (None, "mayDropAll", "noDependents"):
        partial = deepcopy(state)
        reg = partial["routineRegistry"]
        if field is None:
            del reg["dropConditions"]
        else:
            reg["dropConditions"][field] = False
        for a in typed(EXE, path, requests, partial):
            assert a["static"]["status"] == "unsupported" and "outputRoutineRegistry" not in a["static"]
    # An existing hit must not publish a deletion when a later target fails.
    after, = typed(EXE, path, [requests[2]], state)
    compare(3552, after["static"], ("42883", None), state)
    absent = environment([])
    del absent["routineRegistry"]["dropConditions"]
    item, = typed(EXE, path, [requests[1]], absent)
    compare(376, item["static"], ("00000", []), absent)
    for key, value in (("searchPath", ["other", "public"]), ("definitions", [F0, F0]),
                       ("definitions", ['CREATE FUNCTION public."left"() RETURNS int RETURN 1'])):
        partial = deepcopy(state)
        partial["routineRegistry"][key] = value
        item, = typed(EXE, path, [requests[0]], partial)
        assert item["static"]["status"] == "unsupported"
    del state["routineRegistry"]["definitions"]
    item, = typed(EXE, path, [requests[0]], state)
    assert item["static"]["diagnostic"]["code"] == "environment.routineRegistry"


def run(path, db):
    catalog = probes() + probes(True)
    assert len(IDS) == 60 and all(catalog[i]["mode"] == "default" for i in IDS)
    sql = [catalog[i]["sql"] for i in IDS]
    left = typed(EXE, path, sql, {"tables": []})
    canonical = [row["canonical"] for row in left]
    pairs = list(zip(IDS, sql, canonical, strict=True))
    assert digest(pairs) == PIN
    right = typed(EXE, path, canonical, {"tables": [], "rawModeVariables": []})
    for (i, s, c), a, b in zip(pairs, left, right, strict=True):
        assert a["ast"] == b["ast"] and a["static"] == b["static"], i
        compact(i, a)
        if i in {122, 376, 377, 379, 3537, 3542, 3549, 3551, 3552, 3559, 3568, 4075, 4091}:
            for text in (s, c):
                checked_report(EXE, path, text, a["static"])
    controls(path)
    fresh = typed(EXE, path, sql + canonical, None)
    for label, definitions in SCENARIOS.items():
        state = environment(definitions)
        with db.transaction(force_rollback=True):
            installs = install(db, definitions)
            a = typed(EXE, path, sql, state)
            b = typed(EXE, path, canonical, state)
            results = []
            for n, ((i, s, c), before, after) in enumerate(zip(pairs, a, b, strict=True)):
                actual = observe(db, installs, s)
                assert actual == observe(db, installs, c) and before["static"] == after["static"], (label, i)
                compare(i, before["static"], actual, state)
                if label == "absent":
                    for row in (fresh[n], fresh[n + len(IDS)]):
                        verdict = row["static"]
                        assert verdict["status"] == before["static"]["status"] and "staticContract" not in verdict
                        if actual[0] != "00000":
                            assert verdict["diagnostic"]["code"] == "postgresql." + actual[0]
                if i in {122, 376, 377, 379, 3537, 3542, 3547, 3550, 3551, 3552, 3559, 3568, 4077}:
                    checked_report(EXE, path, c, before["static"])
                results.append((i, actual))
            assert digest(results) == OUTCOMES[label]
            print("Routine drop registry", label, dict(Counter(r[0] for _, r in results)))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--local-bin", required=True)
    args = parser.parse_args()
    with local_cluster(args.local_bin) as db, TemporaryDirectory() as tmp:
        run(Path(tmp) / "schema.json", db)


if __name__ == "__main__":
    main()
