"""Independent controls for the positional grammar audit."""
import unittest
from contextlib import nullcontext
from pathlib import Path
from unittest.mock import patch

from check_postgresql_pair_boundary import first_sets
import quantified_precedence as precedence


class PairBoundaryTests(unittest.TestCase):
    def test_nullable_suffix_and_recursive_first(self):
        rules = [{"lhs": "expr", "rhs": ["expr", "+", "atom"]},
                 {"lhs": "expr", "rhs": ["opt", "atom"]},
                 {"lhs": "opt", "rhs": []},
                 {"lhs": "opt", "rhs": ["+"]},
                 {"lhs": "atom", "rhs": ["id"]}]
        first = first_sets(rules, {"id", "+"}, {"id": 1, "+": 2, "expr": 3, "opt": 4, "atom": 5})
        self.assertEqual(first(["expr"], 1), 6)
        self.assertEqual(first(["opt", "atom"], 1), 6)
        self.assertEqual(first(["opt"], 1), 5)
        self.assertEqual(first([], 1), 1)
        self.assertEqual(first(["atom", "opt"], 1), 2)

    def test_wrong_ast_fails_even_with_right_rendering(self):
        # Use the correct canonical SQL and assign the bare expression
        # the opposite parenthesization. The AST check must fail first.
        def wrong_tree(_binary, _path, inputs, _schema):
            return [{"canonical": q, "ast": {"group": "right" if i % 3 == 2 else "left"}}
                    for i, q in enumerate(inputs)]

        rows = list(precedence.cases())
        left = {q: False for _, q, _, _ in rows}
        right = {q: True for q in left}
        with patch.object(precedence, "connection", return_value=nullcontext(None)), \
                patch.object(precedence, "native", return_value="160015"), \
                patch.object(precedence, "compile_oracle", return_value=None), \
                patch.object(precedence, "compare_trees", side_effect=[left, right]), \
                patch.object(precedence, "typed", side_effect=wrong_tree):
            with self.assertRaisesRegex(AssertionError, "groups quantified operator incorrectly"):
                precedence.check(None, Path("."))


if __name__ == "__main__":
    unittest.main()
