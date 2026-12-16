"""Mutation checks on prior checked-tier acceptances of invalid literal inputs."""
import csv
import unittest

from audit_postgresql_open_tiers import PRIOR_AUDIT, prior_literal_errors


class PriorLiteralErrors(unittest.TestCase):
    def setUp(self):
        previous, resolved = [], {}
        with PRIOR_AUDIT.open(encoding="utf-8") as f:
            for row in csv.DictReader(f, delimiter="\t"):
                state = row["selectSqlstate"]
                if row["checkedStatus"] != "checked" or state in ("", "00000"):
                    continue
                key = row["sqlSha256"]
                previous.append({"sqlSha256": key, "canonicalSha256": row["canonicalSha256"],
                                 "sourceNative": {"sqlstate": state}})
                resolved[key] = {form: {tier: {"code": "postgresql." + state,
                                              "status": "rejected" if tier == "checked" else "invalid"}
                                        for tier in ("typed", "contract", "checked")}
                                 for form in ("source", "canonical")}
        self.report = {"previouslyOpenSelects": previous, "resolvedSelects": resolved}
        self.first = previous[0]
        self.key = self.first["sqlSha256"]

    def test_prior_results_remain_negative_in_both_modes(self):
        self.assertEqual(sum(prior_literal_errors(self.report).values()), 44)
        self.report["resolvedSelects"][self.key]["canonical"]["checked"]["status"] = "checked"
        with self.assertRaisesRegex(AssertionError, "missed literal error"):
            prior_literal_errors(self.report)

    def test_refusal_cannot_disappear(self):
        del self.report["resolvedSelects"][self.key]
        with self.assertRaisesRegex(AssertionError, "lost literal decision"):
            prior_literal_errors(self.report)

    def test_wrong_canonical_input(self):
        self.first["canonicalSha256"] = "a" * 64
        with self.assertRaisesRegex(AssertionError, "changed literal observation"):
            prior_literal_errors(self.report)


if __name__ == "__main__":
    unittest.main()
