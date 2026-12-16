"""Tests for adjacency replay and the boundary between syntax and actions."""
import unittest

from check_postgresql_production_pairs_cli import assess, observed_edges, probes


class ProductionPairs(unittest.TestCase):
    rules = [{"lhs": "$accept", "rhs": ["parse_toplevel", "$end"]},
             {"lhs": "parse_toplevel", "rhs": ["list"]},
             {"lhs": "list", "rhs": ["item", "';'", "item"]},
             {"lhs": "item", "rhs": []},
             {"lhs": "item", "rhs": ["SELECT"]}]
    names = {"parse_toplevel", "list", "item"}

    def test_nullable_repeated_positions(self):
        self.assertEqual(observed_edges([1, 2, 3, 3], self.rules, self.names),
                         {(1, 0, 2), (2, 0, 3), (2, 2, 3)})
        self.assertEqual(observed_edges([1, 2, 4, 3], self.rules, self.names),
                         {(1, 0, 2), (2, 0, 4), (2, 2, 3)})

    def test_incomplete_deduplicated_and_forged_trees(self):
        for ids in ([], [True, 2, 3, 4], [1, 2, 3], [1, 4], [1, 2, 3, 3, 4], [1, 2, 3, 0], [1, 2, 3, 5]):
            with self.subTest(ids=ids), self.assertRaises(AssertionError):
                observed_edges(ids, self.rules, self.names)

    def test_native_rejection_requires_appropriate_evidence(self):
        row = {"mode": "default", "sql": "SELECT 1"}
        rejected = {"status": "grammar-rejected"}
        self.assertEqual(assess(row, "42601", None, rejected)[0], "syntaxRejected")
        for native, edges in [("00000|1", None), ("0A000", None), ("42601", set())]:
            with self.assertRaises(AssertionError):
                assess(row, native, edges, rejected)
        action = dict(rejected, evidence="postgresql-raw-action", diagnostic={"code": "postgresql.42601"})
        self.assertEqual(assess(row, "42601", set(), action)[0], "nativeRejectedByAction")
        with self.assertRaises(AssertionError):
            assess(row, "0A000", set(), action)

    def test_generator_keeps_each_target_once(self):
        rows = probes()
        self.assertEqual(len({(r["mode"], r["sql"]) for r in rows}), 18201)
        targets = [edge for row in rows for edge in row["targets"]]
        self.assertEqual(len(targets), 24266)
        self.assertEqual(len(set(targets)), len(targets))
        extra = probes(contextual=True)
        self.assertEqual(len(extra), 228)
        self.assertEqual(len({(r["mode"], r["sql"]) for r in rows + extra}), 18429)
        self.assertTrue({t for row in extra for t in row["targets"]} <= set(targets))
        spellings = {row["sql"] for row in extra}
        self.assertIn("ANALYZE ( FORMAT JSON )", spellings)
        self.assertIn("DELETE FROM witness_1 WHERE NOT BETWEEN", spellings)


if __name__ == "__main__":
    unittest.main()
