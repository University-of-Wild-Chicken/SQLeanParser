#!/usr/bin/env python3
"""Compare Procedure call and registry drop grammar pairs against isolated PostgreSQL 16.15 catalogs."""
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

IDS = [48, 480, 3535, 3536, 3541, 3546, 13732, 13797, 13862]
PIN = "ebe6464a7a2b50b427b422ed9c0048e23f28a1ec3d1c750c078338131b875978"
EXCLUDED = {480}
OUTCOMES = {
    "absent": "e92e0d2ac376eaf4edfb5e458b6d2d28a01188b154061862ca995ec1660bf768",
    "procedures": "1292a5aac016a65346681e7ff447cb13351a6acf52b944394e316b801d25d6a0",
    "functions": "2271bb5763d89cc893edfd3ca5bb982b7fa7f07e4d3a4799c763d6ccd50e9a60",
    "mixed": "97604afe891b8077dd445795915629e12a2139cc87eb7167ad9ac2abd610ba51"
}


def authorize(pairs):
    if digest(pairs) != PIN or [i for i, _, _ in pairs] != IDS:
        raise AssertionError("Unreviewed Procedure call and registry drop statements")


DECLARATIONS = {
    ("p", ()): "CREATE PROCEDURE public.witness_1() LANGUAGE SQL AS $$SELECT 1$$",
    ("p", (1700,)): "CREATE PROCEDURE public.witness_1(witness_1 numeric) LANGUAGE SQL AS $$SELECT 1$$",
    **{("f", (23,)*n): f"CREATE FUNCTION public.witness_1({', '.join(['int']*n)}) "
                      "RETURNS int LANGUAGE SQL AS $$SELECT 1$$" for n in range(4)},
}
SCENARIOS = {
    "absent": [],
    "procedures": [("p", ()), ("p", (1700,))],
    "functions": [("f", (23,)*n) for n in range(4)],
    "mixed": [("p", ()), ("p", (1700,)), ("f", (23,)), ("f", (23, 23)), ("f", (23, 23, 23))],
}


def scenarios(db):
    for mode, rows in SCENARIOS.items():
        with db.transaction(force_rollback=True):
            for row in rows:
                db.execute(DECLARATIONS[row])
            yield mode, db


def inventory(db):
    routines = db.execute("""SELECT prokind,proargtypes::oid[] FROM pg_proc
        WHERE proname='witness_1' AND pronamespace='public'::regnamespace ORDER BY oid""")
    definitions = [DECLARATIONS[k, tuple(t)] for k, t in routines]
    return dict(tables=[], routineRegistry=dict(searchPath=["public"], definitions=definitions,
                dropConditions=dict(mayDropAll=True, noDependents=True)))


def controls(mode, state):
    if mode == "functions":
        for flag in ("mayDropAll", "noDependents"):
            partial = deepcopy(state)
            partial["routineRegistry"]["dropConditions"][flag] = False
            yield "DROP FUNCTION witness_1(integer)", partial, "unsupported"
        missing = deepcopy(state)
        del missing["routineRegistry"]["dropConditions"]
        yield "DROP FUNCTION witness_1()", missing, "unsupported"
        yield "CALL witness_1()", dict(tables=[], routineRegistry={}), "invalid"


def observe(db, sql):
    with db.transaction(force_rollback=True):
        try:
            db.execute(sql)
        except psycopg.Error as exc:
            return exc.sqlstate, None
        return "00000", inventory(db)


def compact(i, item):
    doc = item["static"]
    spec = doc["staticContract"]
    (kind, node), = item["ast"].items()
    assert node["command"] == spec["command"] and "routineRegistry" in spec["obligations"]
    assert "outputRoutineRegistry" not in doc and "resolvedProcedure" not in doc
    if kind == "procedureCall":
        if i in {48, 13732, 13797, 13862}:
            from check_role_routine_lookup_cli import restore
            doc = restore(doc, "42883")
        assert spec["kind"] == "procedure-call-prerequisites"
        assert ("named-argument-positions" in spec["obligations"]) == bool(node["command"]["namedArguments"])
    else:
        assert spec["kind"] == "registry-drop-prerequisites"
        assert {"exact-input-identity", "dropConditions.mayDropAll",
                "dropConditions.noDependents"}.issubset(spec["obligations"])
    if i in EXCLUDED:
        assert doc["status"] == "invalid" and doc["refutation"] == "all-call-registries"
        assert spec["obstruction"] == doc["diagnostic"]["code"] == "call.aggregate_form"
    elif i in {3535, 3536, 3541, 3546}:
        from check_routine_removal_effects_cli import inspect
        assert kind == "dropRoutine"
        inspect(item)
    else:
        assert doc["status"] == "unsupported" and doc["diagnostic"]["code"] == "call_environment"


def compare(i, doc, observed):
    from check_call_inputs_cli import expected_code
    code, after = observed
    assert "staticContract" not in doc
    if code == "00000":
        assert doc["status"] == "valid", (i, doc)
        if i in {3535, 3536, 3541, 3546}:
            assert doc["routineDropped"] and doc["outputRoutineRegistry"] == after["routineRegistry"]
        else:
            selected = doc["resolvedProcedure"]
            assert selected["schema"] == "public" and selected["name"] == "witness_1"
            assert selected["inputTypes"] == ([] if i == 48 else ["NUMERIC"]), (i, selected)
            assert doc["outputColumns"] == []
    else:
        state = "42809" if doc.get("diagnostic", {}).get("code") == "call_function" else expected_code(doc)
        assert doc["status"] == "invalid" and state == code, (i, code, doc)
        assert "outputRoutineRegistry" not in doc and "resolvedProcedure" not in doc


def run(path, db):
    catalog = probes() + probes(True)
    assert all(catalog[i]["mode"] == "default" for i in IDS)
    sql = [catalog[i]["sql"] for i in IDS]
    left = typed(EXE, path, sql, {"tables": []})
    canonical = [r["canonical"] for r in left]
    pairs = list(zip(IDS, sql, canonical, strict=True))
    authorize(pairs)
    right = typed(EXE, path, canonical, {"tables": [], "rawModeVariables": []})
    for (i, s, _), a, b in zip(pairs, left, right, strict=True):
        assert a["ast"] == b["ast"] and a["static"] == b["static"], i
        compact(i, a)
        checked_report(EXE, path, s, a["static"])
    fresh = typed(EXE, path, sql + canonical, None)
    successes = set()
    for mode, conn in scenarios(db):
        state = inventory(conn)
        for text, env, expected in controls(mode, state):
            item, = typed(EXE, path, [text], env)
            assert item["static"]["status"] == expected
        left = typed(EXE, path, sql, state)
        right = typed(EXE, path, canonical, state)
        results = []
        for n, ((i, s, c), a, b) in enumerate(zip(pairs, left, right, strict=True)):
            actual = observe(conn, s)
            assert actual == observe(conn, c) and a["static"] == b["static"], (mode, i)
            compare(i, a["static"], actual)
            if mode == "absent":
                for doc in (fresh[n]["static"], fresh[n+len(IDS)]["static"]):
                    assert doc["status"] == a["static"]["status"] and "staticContract" not in doc, (i, doc)
                    if actual[0] != "00000":
                        assert doc["diagnostic"]["code"] == "postgresql." + actual[0], (i, doc, actual)
            if i in set(IDS):
                checked_report(EXE, path, c, a["static"])
            if actual[0] == "00000":
                successes.add(i)
            results.append((i, actual[0]))
        assert inventory(conn) == state and digest(results) == OUTCOMES[mode], mode
        print("Procedure call and registry drop", mode, dict(Counter(code for _, code in results)))
    assert successes == set(IDS) - EXCLUDED, successes


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--local-bin", required=True)
    args = parser.parse_args()
    with local_cluster(args.local_bin) as db, TemporaryDirectory() as tmp:
        run(Path(tmp) / "schema.json", db)


if __name__ == "__main__":
    main()

