#!/usr/bin/env python3
"""DROP preflight from existing closed names, without a dependency graph."""
from argparse import ArgumentParser
from collections import Counter
from copy import deepcopy
from pathlib import Path
from tempfile import TemporaryDirectory

from check_address_production_pairs_cli import checked_report, digest
from check_assurance_cli import EXE
from check_closed_drop_cli import GENERATED as CLOSED_RELATIONS, lookup as closed_drop
from check_domain_production_pairs_cli import typed
from check_initial_database_transitions_cli import local_cluster
from check_postgresql_grammar_cli import require
from check_postgresql_production_pairs_cli import probes
from check_removal_production_pairs_cli import (
    ARRAY_ROOT, CONCURRENT_CONFLICT, FAMILY, REVIEWED, SETUPS, conditional, observe, read_graph, scalar,
)


# Pin decision and native SQLSTATE per production. Include deferred rows.
RESULTS = {
    ("absent", "objectOwners"): "d47b0ef6770a96322fcc8f51dfadd320e1188cc3a9c8efc5969b8b95f180e2c7",
    ("absent", "renameState"): "d47b0ef6770a96322fcc8f51dfadd320e1188cc3a9c8efc5969b8b95f180e2c7",
    ("present", "objectOwners"): "54f3dbd93cb6b78964d66a4df45f2aa537e514a440f24fdd68ac2587b01b022d",
    ("present", "renameState"): "778fd234e04ef3b83e4d35441ec66158db8c10a06dfaf55f8c7f9c0a2f03c4ab",
    ("overloaded", "objectOwners"): "62e1adde91c9e02a728c59f36a23e594b5f231488dba76799082822b95801d5d",
    ("overloaded", "renameState"): "2a97b123587fc207ccad74e3b494dbf32db64af04c2b92e74e46ec19454c22f1",
}


def reviewed(binary, path):
    catalog = probes() + probes(True)
    ids = [i for i in FAMILY if i < 30000]
    sources = [catalog[i]["sql"] for i in ids]
    reports = typed(binary, path, sources, {"tables": []})
    pairs = [(i, s, r["canonical"]) for i, s, r in zip(ids, sources, reports, strict=True)]
    require(len(ids) == 202 and digest(pairs) == REVIEWED, "changed DROP cases")
    selected = [x for x in pairs if FAMILY[x[0]] in {"objectDropState", "routineDropState"}
                and x[0] not in ARRAY_ROOT | CONCURRENT_CONFLICT]
    # Replay the whole group with the richer snapshot, including commands
    # whose targets were provably absent in the empty compact profile.
    for i, q, r in zip(ids, sources, reports, strict=True):
        if i in CLOSED_RELATIONS:
            closed_drop(r["static"], "IF EXISTS" in q)
        elif FAMILY[i] in {"objectDropState", "routineDropState"} and i not in ARRAY_ROOT | CONCURRENT_CONFLICT:
            if FAMILY[i] == "routineDropState":
                # Validate any projected deletion graph before recovering
                # the earlier open request used by these lookup controls.
                from check_routine_drop_actions_cli import generated
                row = generated(i, r)
                require(row["status"] == "unsupported" and row["diagnostic"]["code"] == "routine_drop.catalog",
                        ("changed compact routine lookup", i))
            elif not conditional(i, r):
                from check_object_visibility_cli import GENERATED, restore
                row = r["static"]
                if i in GENERATED:
                    row = restore(row, "42809" if q.startswith("DROP DOMAIN ") else "2BP01")
                require(row["status"] == "unsupported", ("changed compact frontier", i))
    require(len(selected) == 150, "changed removal population")
    return selected


def replay(binary, path, label, env, pairs, actual, initial):
    left = typed(binary, path, [s for _, s, _ in pairs], env)
    right = typed(binary, path, [c for _, _, c in pairs], env)
    counts = Counter()
    rows = []
    for (i, s, c), a, b in zip(pairs, left, right, strict=True):
        m = a["static"]
        require(a["ast"] == b["ast"] and a["canonical"] == c == b["canonical"] and m == b["static"],
                ("rendering", label, i, a, b))
        require("outputObjectDropState" not in m and "outputRoutineDropState" not in m,
                ("invented graph", label, i, m))
        routine = FAMILY[i] == "routineDropState"
        refutation = "routine-drop-lookup" if routine else "object-drop-lookup"
        field = "resolvedRoutineOids" if routine else "resolvedObjectAddresses"
        code, after = actual[i]
        status = m["status"]
        if status == "invalid":
            require(code != "00000" and m["diagnostic"]["code"] == "postgresql." + code
                    and m.get("refutation") == refutation and m["externalConditions"],
                    ("refused", label, i, s, code, m))
        elif status == "valid":
            require(code == "00000" and after == initial and m["catalogUnchanged"]
                    and m[field] and all(v is None for v in m[field])
                    and m["removedAddresses"] == [] and m["externalConditions"],
                    ("skipped", label, i, s, code, m))
        else:
            require(status == "unsupported", ("unexpected status", label, i, s, m))
        if i in {344, 347, 348, 353, 2888, 2897, 2956, 2977, 122, 3537, 3559}:
            checked_report(binary, path, s, m)
        counts[status] += 1
        rows.append((i, status, code))
    require(digest(rows) == RESULTS[label], ("changed outcomes", label, counts, digest(rows)))
    return counts


def guards(binary, path, db, names, query, initial):
    # A matching table in objectOwners is authoritative even for the single
    # relation fast path. A live target needs its dependency graph.
    owner = names["owners"]
    controls = [
        ("DROP TABLE witness_1", "00000", None),
        ("DROP TABLE IF EXISTS witness_1", "00000", None),
        ("DROP VIEW IF EXISTS witness_1", "42809", "42809"),
        ("DROP TABLE missing", "42P01", "42P01"),
        ("DROP TABLE IF EXISTS missing", "00000", "00000"),
        ("DROP VIEW IF EXISTS missing", "00000", "00000"),
        ("DROP TABLE witness_1, missing", "42P01", "42P01"),
        ("DROP TABLE IF EXISTS witness_1, missing", "00000", None),
        ("DROP FUNCTION witness_1(witness_1.a%TYPE)", "00000", None),
        ("DROP FUNCTION witness_1", "42725", "42725"),
        ("DROP FUNCTION left", "2BP01", "2BP01"),
        ("DROP FUNCTION left, missing", "42883", "42883"),
        ("DROP FUNCTION IF EXISTS missing, left", "2BP01", "2BP01"),
        ("DROP FUNCTION public.witness_1(int) CASCADE", "00000", None),
        ("DROP TYPE int, missing", "42704", "42704"),
        ("DROP TYPE IF EXISTS missing, int", "2BP01", "2BP01"),
        ("DROP TYPE IF EXISTS missing, missing CASCADE", "00000", "00000"),
        ("DROP TRIGGER IF EXISTS missing ON witness_1", "00000", None),
    ]
    env = {"tables": [], "objectOwners": owner, "rawModeVariables": []}
    results = typed(binary, path, [s for s, _, _ in controls], env)
    for (sql, expected, prediction), row in zip(controls, results, strict=True):
        code, after = observe(db, query, sql)
        require(code == expected and (code, after) == observe(db, query, row["canonical"]),
                ("native control", sql, code))
        m = row["static"]
        if prediction is None:
            require(m["status"] == "unsupported", (sql, m))
        elif prediction == "00000":
            require(m["status"] == "valid" and m["catalogUnchanged"] and initial == after,
                    ("no-op", sql, m))
        else:
            require(m["status"] == "invalid" and m["diagnostic"]["code"] == "postgresql." + prediction,
                    ("lookup", sql, m))
        checked_report(binary, path, sql, m)
    partial = deepcopy(owner)
    partial["closedNames"].remove(["pg_type", "int4"])
    ordinary = deepcopy(owner)
    for role in ordinary["roles"]:
        role["superuser"] = False
    # A non-superuser also needs the schema ownership facts. The type
    # lookup itself is still closed.
    ordinary["closedNames"].remove(["pg_namespace", "pg_catalog"])
    for env in ({"objectOwners": partial}, {"objectOwners": ordinary},
                {"objectOwners": owner, "renameState": names},
                {"objectOwners": {**owner, "searchPath": ["pg_temp_1", *owner["searchPath"]]}},
                {"objectOwners": {**owner, "closedNames": None}}):
        row, = typed(binary, path, ["DROP TYPE int"], {"tables": [], **env})
        require(row["static"]["status"] == "unsupported", ("unestablished lookup", row["static"]))


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=EXE)
    parser.add_argument("--local-bin", type=Path, required=True)
    args = parser.parse_args()
    totals = {"objectOwners": Counter(), "renameState": Counter()}
    with TemporaryDirectory() as tmp:
        path = Path(tmp) / "schema.json"
        pairs = reviewed(args.binary, path)
        with local_cluster(args.local_bin) as db:
            require(scalar(db, "SHOW allow_system_table_mods") == "off", "unsafe cluster settings")
            for label, setup in SETUPS.items():
                with db.transaction(force_rollback=True):
                    if setup:
                        db.execute(setup)
                    state, query, initial = read_graph(db)
                    names = state["graph"]["names"]
                    if label == "present":
                        guards(args.binary, path, db, names, query, initial)
                    actual = {}
                    for i, s, c in pairs:
                        actual[i] = observe(db, query, s)
                        require(actual[i] == observe(db, query, c), ("native rendering", label, i))
                    for key, facts in (("objectOwners", names["owners"]), ("renameState", names)):
                        env = {"tables": [], key: facts}
                        totals[key].update(replay(args.binary, path, (label, key), env, pairs, actual, initial))
    require(totals["objectOwners"] == dict(valid=80, invalid=276, unsupported=94)
            and totals["renameState"] == dict(valid=86, invalid=282, unsupported=82), totals)
    print("Verified 150 DROP pairs across three PostgreSQL 16.15 catalogs with each name ledger,",
          "18 precedence controls and five incomplete or conflicting ledgers.", totals)


if __name__ == "__main__":
    main()
