#!/usr/bin/env python3
"""Verify which inputs the four visible-expression reports count, offline."""
import argparse
from collections import Counter
from itertools import islice
import json
from pathlib import Path

import audit_visible_expression_trees as trees
import check_visible_expression_bodies_cli as bodies
import check_visible_expressions_cli as queries
import check_visible_table_expressions_cli as tables
from check_postgresql_bootstrap_cli import fingerprint
from check_postgresql_grammar_cli import require


def check(folder):
    paths = trees.PATHS
    require(paths == queries.PATHS == tables.PATHS == bodies.PATHS, "search paths differ")
    binaries = set()
    counts, shapes = Counter(), Counter()
    contexts, sources = set(), set()

    def add(group, sql, definitions, table=None):
        key = fingerprint([sql, sorted(definitions), table])
        require(key not in contexts, ("repeated input", group, sql))
        contexts.add(key)
        sources.add(sql)
        counts[group] += 1

    def verify(group, report, inputs):
        data = json.loads((folder / (report + ".json")).read_bytes())
        binaries.add((data["binarySha256"], data["priorBinarySha256"], data["postgresSha256"]))
        require(data["sourcesSha256"] == fingerprint(inputs) and data["serverVersion"] == 160015
                and data["programs"] == counts[group] and data["contexts"] == len(paths) * counts[group]
                and set(data["profiles"]) == set(paths), ("changed population", report))
        return data

    ddl, items = queries.cases()
    for sql in items.values():
        add("queries", sql, ddl)
    verify("queries", "visible-expressions", [ddl, items])
    ddl, table, items = tables.cases()
    for sql in items.values():
        add("tables", sql, ddl, table)
    verify("tables", "visible-table-expressions", [ddl, table, items])
    ddl, items = bodies.definitions(), list(bodies.cases())
    for _, _, sql in items:
        add("wrappers", sql, ddl)
    verify("wrappers", "visible-expression-bodies", [ddl, items])

    # Derive the relation directly from the signature inventory, independently
    # of which argument positions and child declarations the generator picks.
    facts = trees.catalog.stock_identities()
    possible = {(outer.oid, i, inner.oid) for outer in facts if len(outer.inputs) > 1
                for i, typ in enumerate(outer.inputs) for inner in facts if inner.inputs and inner.output == typ}
    sample, _ = trees.population(facts)
    stream = trees.programs(facts, sample, True)
    seen, batches = set(), []
    changes = calls = 0
    while batch := list(islice(stream, trees.BATCH)):
        batches.append(fingerprint([(c.sql, c.definitions) for c in batch]))
        for case in batch:
            add("trees", case.sql, case.definitions)
            if case.shape in ("slot", "child", "pair"):
                [(position, node)] = case.tree.children
                edge = (case.tree.fact.oid, position, node.fact.oid)
                require(not node.children and edge not in seen, ("unexpected pair", case.sql))
                seen.add(edge)
            shapes[case.shape] += 1
            changes += case.results[case.tree.fact.oid] != case.tree.fact.output
            calls += sum(1 for _ in case.tree.postorder())
    tree_report = verify("trees", "trees-all", batches)
    require(len(binaries) == 1, "reports use different executables")
    require(possible == seen and len(seen) == tree_report["inventory"]["eligiblePairs"],
            ("missing or extra pair", len(possible - seen), len(seen - possible)))
    require(tree_report["allPairs"] and tree_report["paths"] == paths and tree_report["shapes"] == shapes
            and tree_report["rootTypeChanges"] == changes and tree_report["callsPerPath"] == calls,
            "nested call inventory differs")
    return dict(programs=counts, distinctSources=len(sources), inputContexts=len(contexts), paths=paths,
                contexts=len(paths) * len(contexts), declarationsAndSourcesSha256=fingerprint(sorted(contexts)),
                pairsSha256=fingerprint(sorted(seen)), shapes=shapes, eligiblePairs=len(seen),
                occurrencesPerPath=calls, rootTypeChanges=changes)


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--reports", required=True, type=Path, help="Directory containing all four reports")
    args = cli.parse_args()
    result = check(args.reports)
    require(result == json.loads((args.reports / "population.json").read_bytes()), "population changed")
    print(result["contexts"], "distinct contexts,", result["eligiblePairs"], "compatible pairs")
