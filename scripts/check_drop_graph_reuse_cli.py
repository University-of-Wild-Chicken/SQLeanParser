#!/usr/bin/env python3
"""Compare cross-family DROP graph reuse with PostgreSQL 16.15 in rolled-back catalogs."""
import argparse
from collections import Counter
from copy import deepcopy
from pathlib import Path
from tempfile import TemporaryDirectory

from check_address_production_pairs_cli import checked_report, digest
from check_assurance_cli import EXE
from check_drop_authority_cli import authority
from check_drop_lookup_cli import reviewed
from check_initial_database_transitions_cli import local_cluster
from check_postgresql_grammar_cli import require
from check_removal_production_pairs_cli import FAMILY, SETUPS, compare, observe, read_graph, scalar
from check_role_prerequisites_cli import paired

GUEST = {122, 345, 346, 348, 350, 377, 379, 2882, 2885, 2887, 2892, 2894,
         2896, 2897, 2915, 2920, 2921, 2922, 2956, 2958, 3537, 3545, 3547, 4087}
PIN = "ef0596618b393675b5def185ef394f1122b0c474b8add810e3f04cf6e40e9917"
COUNTS = {"00000": 139, "2BP01": 69, "3F000": 3, "42501": 18, "42704": 62,
          "42725": 10, "42809": 50, "42883": 97, "42P01": 12}


def reports(args, path, env, cases):
    forms, docs = paired(args.binary, path, env, [q for _, q, _ in cases])
    for (i, q, expected), form, doc in zip(cases, forms, docs, strict=True):
        require(expected is None or form == expected, ("DROP rendering", i, form))
        for text in (q, form):
            checked_report(args.binary, path, text, doc)
        yield i, q, form, doc


def pending(doc, case):
    require(doc["status"] == "unsupported" and not any(k.startswith("output") for k in doc)
            and "removedAddresses" not in doc, ("insufficient DROP evidence", case, doc.get("diagnostic")))


def replay(args, db, path, cases, label, rows):
    state, query, initial = read_graph(db)
    graph = state["graph"]
    if label == "guest":
        db.execute("SET LOCAL ROLE drop_guest")
        graph["names"] = authority(db, graph["names"])
        cases = [p for p in cases if p[0] in GUEST]
        require(len(cases) == len(GUEST), "guest DROP cohort")
    projected = dict(state, inTransactionBlock=None, databaseEncoding=None, collationEncodings=[])
    controls = 0
    for group, tag, data in [("routineDropState", "objectDropState", state),
                             ("objectDropState", "routineDropState", graph)]:
        batch = [p for p in cases if FAMILY[p[0]] == group]
        env = dict(tables=[], **{tag: data})
        for i, q, c, doc in reports(args, path, env, batch):
            case = label, i, q
            actual = observe(db, query, q)
            require(actual == observe(db, query, c), ("native DROP canonical", case))
            if " CONCURRENTLY " in q or (q.startswith("DROP COLLATION ") and state["collationEncodings"]):
                pending(doc, case)
                controls += 1
                continue
            if args.baseline:
                pending(doc, case)
            else:
                compare(doc, actual, projected if group == "objectDropState" else state, initial, case)
            code, result = actual
            removed = len(initial["nodes"]) - len(result["nodes"]) if result else None
            rows.append((label, i, q, c, code, removed))
    require(scalar(db, query) == initial, ("DROP leaked past rollback", label))
    if label == "present":
        controls += guards(args, path, graph, state)
    return controls


def guards(args, path, graph, state):
    object_q = "DROP TABLE witness_1, witness_1"
    routine_q = "DROP FUNCTION witness_1(integer)"
    owners = graph["names"]["owners"]
    cases = []
    for kind, q, data in [("routineDropState", object_q, graph), ("objectDropState", routine_q, state)]:
        env = dict(tables=[], **{kind: data})
        for key, value in [("rawModeVariables", ["x"]), ("unknown", {}), ("objectOwners", owners)]:
            cases.append(({**env, key: value}, q))
        for mode in ["legacy", "open-key", "open-dependencies", "temporary", "path"]:
            current = deepcopy(env)
            altered = current[kind] if kind == "routineDropState" else current[kind]["graph"]
            o = altered["names"]["owners"]
            if mode == "legacy":
                o["closedNames"] = None
            elif mode == "open-key":
                key = ["pg_class" if kind == "routineDropState" else "pg_proc", "witness_1"]
                o["closedNames"].remove(key)
            elif mode == "open-dependencies":
                altered["closed"] = []
            elif mode == "temporary":
                altered["temporarySchema"] = "pg_temp_2"
            else:
                o["searchPath"] = ["public"]
            cases.append((current, q))
    unequal = deepcopy(state)
    unequal["closedNames"].remove(["pg_proc", "witness_1"])
    cases.append((dict(tables=[], objectDropState=unequal), routine_q))
    for j, (env, q) in enumerate(cases):
        for _, _, _, doc in reports(args, path, env, [(j, q, None)]):
            pending(doc, ("guard", j, q))
    return len(cases)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--binary", type=Path, default=EXE)
    p.add_argument("--local-bin", type=Path, required=True)
    p.add_argument("--baseline", action="store_true")
    args = p.parse_args()
    controls = 0
    rows = []
    with TemporaryDirectory() as tmp, local_cluster(args.local_bin) as db:
        require(scalar(db, "SHOW allow_system_table_mods") == "off", "protected bootstrap objects")
        path = Path(tmp) / "graph.json"
        cases = reviewed(args.binary, path)
        db.execute("CREATE ROLE drop_guest")
        for label, setup in [*SETUPS.items(), ("guest", SETUPS["present"])]:
            with db.transaction(force_rollback=True):
                if setup:
                    db.execute(setup)
                controls += replay(args, db, path, cases, label, rows)
    totals = dict(sorted(Counter(r[-2] for r in rows).items()))
    changes = sum(bool(r[-1]) for r in rows)
    print("DROP graph reuse", len(rows), totals, "changes", changes, "guards", controls, digest(rows))
    require(digest(rows) == PIN and totals == COUNTS and controls == 31, ("DROP graph drift", totals))


if __name__ == "__main__":
    main()
