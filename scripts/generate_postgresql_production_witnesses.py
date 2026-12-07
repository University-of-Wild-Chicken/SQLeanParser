#!/usr/bin/env python3
"""Generate concrete SQL witnesses from the pinned PostgreSQL productions.

The output contains only input to the parser. The replay gate measures the
production IDs actually present in the resulting certificates.
"""
from __future__ import annotations

import argparse
from collections import defaultdict
from heapq import heappop, heappush
from itertools import count
import json

from generate_postgresql_grammar_examples import FIXTURES, grammar, spell, terminals, tree

OUTPUT = FIXTURES / "production_witnesses.jsonl"
MODES = {
    "MODE_TYPE_NAME": "type-name",
    "MODE_PLPGSQL_EXPR": "plpgsql-expr",
    "MODE_PLPGSQL_ASSIGN1": "plpgsql-assign1",
    "MODE_PLPGSQL_ASSIGN2": "plpgsql-assign2",
    "MODE_PLPGSQL_ASSIGN3": "plpgsql-assign3",
}

# Shortest children can choose an unmodified lookahead or an alternative parse
# of the same text. Use a distinguishing child or keyword in these cases.
CONTEXTUAL_EXAMPLES = (
    ("default", "CREATE RULE x AS ON SELECT TO t DO (NOTIFY x)"),
    ("default", "ALTER TEXT SEARCH CONFIGURATION x ADD MAPPING FOR x WITH time"),
    ("default", "EXPLAIN (FORMAT JSON) SELECT 1"),
    ("default", "WITH time AS (SELECT) SELECT"),
    ("plpgsql-expr", "NOT between"),
)


def terminal_yield(symbols, shortest):
    return tuple(token for symbol in symbols for token in shortest.get(symbol, (symbol,)))


def root_contexts(rules, shortest):
    """Find a minimum-cost prefix and suffix around each nonterminal.

    An edge chooses one child of a production as a hole and fills all siblings
    with their shortest terminal yields. Its cost is that sibling token count.
    Break cost ties by path length, then by the pinned production/child order.
    """
    edges = defaultdict(list)
    for rule in rules:
        rhs = rule["rhs"]
        for index, symbol in enumerate(rhs):
            if symbol in shortest:
                left = terminal_yield(rhs[:index], shortest)
                right = terminal_yield(rhs[index + 1:], shortest)
                edges[rule["lhs"]].append((symbol, left, right))

    order = count()
    queue = [(0, 0, next(order), "parse_toplevel", (), ())]
    contexts = {}
    while queue:
        cost, depth, _, parent, before, after = heappop(queue)
        if parent in contexts:
            continue
        contexts[parent] = (before, after)
        for child, left, right in edges[parent]:
            if child not in contexts:
                heappush(queue, (cost + len(left) + len(right), depth + 1, next(order),
                                 child, before + left, right + after))
    return contexts


def build():
    inventory, by_lhs, _, chosen = grammar()
    rules = [rule for rule in inventory["productions"] if rule["lhs"] != "$accept"]
    keywords = {keyword["token"]: keyword["spelling"] for keyword in inventory["keywords"]}
    shortest = {symbol: tuple(terminals(tree(production, by_lhs, chosen)))
                for symbol, production in chosen.items()}
    contexts = root_contexts(rules, shortest)

    sources = {}
    for rule in rules:
        prefix, suffix = contexts[rule["lhs"]]
        tokens = prefix + terminal_yield(rule["rhs"], shortest) + suffix
        mode = "default"
        if tokens and tokens[0] in MODES:
            mode = MODES[tokens[0]]
            tokens = tokens[1:]
        # The statement-family speller adds a terminator. Fragments and empty
        # productions must retain only the tokens in this particular yield.
        sql = spell(tokens, keywords, 1).removesuffix(";")
        sources[mode, sql] = None
    sources.update(dict.fromkeys(CONTEXTUAL_EXAMPLES))
    return [{"id": f"production-witness-{index:04}", "mode": mode, "sql": sql}
            for index, (mode, sql) in enumerate(sources, 1)]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    cases = build()
    content = "".join(json.dumps(row, ensure_ascii=False) + "\n" for row in cases)
    if args.check:
        if not OUTPUT.is_file() or OUTPUT.read_bytes() != content.encode("utf-8"):
            raise SystemExit(f"stale PostgreSQL production witnesses: {OUTPUT}")
    else:
        OUTPUT.write_bytes(content.encode("utf-8"))
    print(f"PASS: {len(cases)} distinct (mode, SQL) production witness inputs")


if __name__ == "__main__":
    main()
