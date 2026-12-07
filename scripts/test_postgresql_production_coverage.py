"""Boundary regressions for the finite production replay gate."""
import json
import unittest

import check_postgresql_production_coverage as gate


class ProductionCoverageTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.rules, cls.family_rules, cls.domain = gate.denominator()

    def test_inputs_cannot_supply_their_own_evidence(self):
        base = {"id": "a", "mode": "default", "sql": ""}
        for rows in ([dict(base, target=7)], [dict(base, productionIds=[7])],
                     [base, dict(base, id="b")], [base, dict(base, sql="SELECT 1")],
                     [dict(base, mode="unknown")], [dict(base, sql=0)], [dict(base, id="")]):
            with self.subTest(rows=rows), self.assertRaises(AssertionError):
                gate.witnesses("\n".join(map(json.dumps, rows)).encode())
        other = dict(base, id="b", mode="plpgsql-expr")
        self.assertEqual(gate.witnesses("\n".join(map(json.dumps, [base, other])).encode()), [base, other])

    def test_source_reachable_production_and_family_gaps_are_independent(self):
        results = [({"mode": mode, "id": mode}, [root], []) for mode, (root, _) in gate.ROOTS.items()]
        needed = set(range(1, 7)) | {148}
        self.assertTrue(gate.coverage(results, needed, set(), 148)["complete"])
        for variant, rules, families in ((results[:-1], needed, set()), (results, needed | {25}, set()),
                                         (results, needed, {"DropStmt"}),
                                         (results + [(results[0][0], [148], [])], needed, set())):
            with self.subTest(rules=rules, families=families):
                self.assertFalse(gate.coverage(variant, rules, families, 148)["complete"])

    def test_exact_jsonl_order_and_observed_reductions(self):
        row = {"id": "w", "mode": "plpgsql-expr", "sql": ""}
        good = {**gate.COMMON, "status": "grammar-accepted", "sql": "", "tokens": [],
                "parseMode": "plpgsql-expr", "fragmentRoot": "PLpgSQL_Expr",
                "evidence": "context-free-derivation", "sourcePreservation": "exact",
                "statementFamilies": [], "productionIds": [3, 2359]}

        def decode(envelope):
            return list(gate.validated_results([row], json.dumps(envelope).encode(),
                                               self.rules, self.family_rules, self.domain))
        self.assertEqual(decode({"id": "w", "result": good}), [(row, [3, 2359], [])])
        for changes in ({"parseMode": "type-name"}, {"fragmentRoot": "Typename"},
                        {"sql": " "}, {"status": "inconclusive"}, {"productionIds": [3, 2359, 0]},
                        {"productionIds": [3, 2359, 6]}, {"productionIds": [3, 8]},
                        {"productionIds": [3, 2359, 3285]}, {"productionIds": [3, 2359, False]},
                        {"statementFamilies": ["SelectStmt"]}):
            with self.subTest(changes=changes), self.assertRaises(AssertionError):
                decode({"id": "w", "result": {**good, **changes}})
        with self.assertRaises(AssertionError):
            decode({"id": "wrong", "result": good})
        with self.assertRaises(AssertionError):
            list(gate.validated_results([row], b"", self.rules, self.family_rules, self.domain))

    def test_family_claim_requires_its_own_observed_entry(self):
        row = {"id": "w", "mode": "default", "sql": ""}
        report = {**gate.COMMON, "status": "grammar-accepted", "sql": "", "tokens": [],
                  "evidence": "context-free-derivation", "sourcePreservation": "exact",
                  "statementFamilies": ["SelectStmt"], "productionIds": [1, 8]}
        envelope = json.dumps({"id": "w", "result": report}).encode()
        with self.assertRaisesRegex(AssertionError, "family without"):
            list(gate.validated_results([row], envelope, self.rules, self.family_rules, self.domain))

    def test_follow_propagates_through_nullable_and_recursive_contexts(self):
        rules = [{"lhs": lhs, "rhs": rhs} for lhs, rhs in [
            ("$accept", ["root", "$end"]), ("root", ["a", "b", "t"]),
            ("root", ["a"]), ("a", ["c"]), ("c", ["x"]), ("c", ["a", "z"]),
            ("b", []), ("b", ["y"])]]
        self.assertEqual(gate.follow_sets(rules)["c"], {"y", "z", "t", "$end"})

    def test_exception_must_disappear_if_a_lookahead_becomes_possible(self):
        for token in ("TIME", "ORDINALITY"):
            rules = self.rules + [{"id": 3285, "lhs": "stmtmulti", "rhs": ["opt_with", "OptRoleList", token]}]
            with self.subTest(token=token), self.assertRaisesRegex(AssertionError, "no longer holds"):
                gate.with_la_boundary(rules)


if __name__ == "__main__":
    unittest.main()
